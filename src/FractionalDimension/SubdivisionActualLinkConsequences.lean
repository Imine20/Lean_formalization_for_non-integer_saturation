import FractionalDimension.TannerLinkGraph
import FractionalDimension.SubdivisionLinkConsequences

/-! Actual X/Z check-face overlap and seam consequences. Every face retains
its original identifier; a seam is precisely a shared original qubit endpoint. -/
namespace FractionalDimension.Subdivision
variable {X Q Z F : Type*}

/-- Endpoint 0 of an actual face, typed in its fixed check support. -/
def xFaceEndpoint0 (C : TannerSquares X Q Z F) (x : X)
    (f : {f : F // C.x f = x}) : {q : Q // C.HX x q = 1} :=
  ⟨C.q0 f.val, (congrArg (fun c => C.HX c (C.q0 f.val)) f.property).symm.trans (C.xq0 f.val)⟩

/-- Endpoint 1 of an actual face, typed in its fixed check support. -/
def xFaceEndpoint1 (C : TannerSquares X Q Z F) (x : X)
    (f : {f : F // C.x f = x}) : {q : Q // C.HX x q = 1} :=
  ⟨C.q1 f.val, (congrArg (fun c => C.HX c (C.q1 f.val)) f.property).symm.trans (C.xq1 f.val)⟩

/-- The actual face graph at one check; its edges are real common endpoints. -/
def xFaceOverlapGraph (C : TannerSquares X Q Z F) (x : X) :
    SimpleGraph {f : F // C.x f = x} :=
  endpointOverlapGraph (xFaceEndpoint0 C x) (xFaceEndpoint1 C x)

/-- Every original link edge is covered by one of its actual square faces. -/
theorem xLink_edge_covered (C : TannerSquares X Q Z F) (x : X)
    (a b : {q : Q // C.HX x q = 1}) (hab : (xLinkGraph C x).Adj a b) :
    ∃ f : {f : F // C.x f = x},
      (xFaceEndpoint0 C x f = a ∧ xFaceEndpoint1 C x f = b) ∨
      (xFaceEndpoint1 C x f = a ∧ xFaceEndpoint0 C x f = b) := by
  obtain ⟨f, hf, h | h⟩ := hab
  · exact ⟨⟨f, hf⟩, Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩
  · exact ⟨⟨f, hf⟩, Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩

/-- A preconnected actual check link gives its actual face-overlap walks. -/
theorem xFaceOverlapGraph_preconnected (C : TannerSquares X Q Z F) (x : X)
    (hconn : (xLinkGraph C x).Preconnected) :
    (xFaceOverlapGraph C x).Preconnected :=
  endpointOverlapGraph_preconnected (xLinkGraph C x) hconn
    (xFaceEndpoint0 C x) (xFaceEndpoint1 C x) (xLink_edge_covered C x)

/-- With one actual face, preconnectedness gives full connectedness. -/
theorem xFaceOverlapGraph_connected (C : TannerSquares X Q Z F) (x : X)
    (hconn : (xLinkGraph C x).Preconnected) (f : F) (hf : C.x f = x) :
    (xFaceOverlapGraph C x).Connected := by
  letI : Nonempty {f : F // C.x f = x} := ⟨⟨f, hf⟩⟩
  exact ⟨xFaceOverlapGraph_preconnected C x hconn⟩

/-- Unequal face gauges occur across a real shared original incidence seam. -/
theorem xFace_unequal_gauges_share_endpoint {B : Type*}
    (C : TannerSquares X Q Z F) (x : X) (hconn : (xLinkGraph C x).Preconnected)
    (gauge : {f : F // C.x f = x} → B) (hne : ∃ f g, gauge f ≠ gauge g) :
    ∃ f g : {f : F // C.x f = x}, gauge f ≠ gauge g ∧
      (C.q0 f.val = C.q0 g.val ∨ C.q0 f.val = C.q1 g.val ∨
       C.q1 f.val = C.q0 g.val ∨ C.q1 f.val = C.q1 g.val) := by
  obtain ⟨f, g, hfg, h | h | h | h⟩ := unequal_gauges_have_shared_endpoint
    (xLinkGraph C x) hconn (xFaceEndpoint0 C x) (xFaceEndpoint1 C x)
    (xLink_edge_covered C x) gauge hne
  · exact ⟨f, g, hfg, Or.inl (congrArg Subtype.val h)⟩
  · exact ⟨f, g, hfg, Or.inr (Or.inl (congrArg Subtype.val h))⟩
  · exact ⟨f, g, hfg, Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))⟩
  · exact ⟨f, g, hfg, Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))⟩

/-- Endpoint 0 of an actual face, typed in its fixed check support. -/
def zFaceEndpoint0 (C : TannerSquares X Q Z F) (z : Z)
    (f : {f : F // C.z f = z}) : {q : Q // C.HZ z q = 1} :=
  ⟨C.q0 f.val, (congrArg (fun c => C.HZ c (C.q0 f.val)) f.property).symm.trans (C.zq0 f.val)⟩

/-- Endpoint 1 of an actual face, typed in its fixed check support. -/
def zFaceEndpoint1 (C : TannerSquares X Q Z F) (z : Z)
    (f : {f : F // C.z f = z}) : {q : Q // C.HZ z q = 1} :=
  ⟨C.q1 f.val, (congrArg (fun c => C.HZ c (C.q1 f.val)) f.property).symm.trans (C.zq1 f.val)⟩

/-- The actual face graph at one check; its edges are real common endpoints. -/
def zFaceOverlapGraph (C : TannerSquares X Q Z F) (z : Z) :
    SimpleGraph {f : F // C.z f = z} :=
  endpointOverlapGraph (zFaceEndpoint0 C z) (zFaceEndpoint1 C z)

/-- Every original link edge is covered by one of its actual square faces. -/
theorem zLink_edge_covered (C : TannerSquares X Q Z F) (z : Z)
    (a b : {q : Q // C.HZ z q = 1}) (hab : (zLinkGraph C z).Adj a b) :
    ∃ f : {f : F // C.z f = z},
      (zFaceEndpoint0 C z f = a ∧ zFaceEndpoint1 C z f = b) ∨
      (zFaceEndpoint1 C z f = a ∧ zFaceEndpoint0 C z f = b) := by
  obtain ⟨f, hf, h | h⟩ := hab
  · exact ⟨⟨f, hf⟩, Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩
  · exact ⟨⟨f, hf⟩, Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩

/-- A preconnected actual check link gives its actual face-overlap walks. -/
theorem zFaceOverlapGraph_preconnected (C : TannerSquares X Q Z F) (z : Z)
    (hconn : (zLinkGraph C z).Preconnected) :
    (zFaceOverlapGraph C z).Preconnected :=
  endpointOverlapGraph_preconnected (zLinkGraph C z) hconn
    (zFaceEndpoint0 C z) (zFaceEndpoint1 C z) (zLink_edge_covered C z)

/-- With one actual face, preconnectedness gives full connectedness. -/
theorem zFaceOverlapGraph_connected (C : TannerSquares X Q Z F) (z : Z)
    (hconn : (zLinkGraph C z).Preconnected) (f : F) (hf : C.z f = z) :
    (zFaceOverlapGraph C z).Connected := by
  letI : Nonempty {f : F // C.z f = z} := ⟨⟨f, hf⟩⟩
  exact ⟨zFaceOverlapGraph_preconnected C z hconn⟩

/-- Unequal face gauges occur across a real shared original incidence seam. -/
theorem zFace_unequal_gauges_share_endpoint {B : Type*}
    (C : TannerSquares X Q Z F) (z : Z) (hconn : (zLinkGraph C z).Preconnected)
    (gauge : {f : F // C.z f = z} → B) (hne : ∃ f g, gauge f ≠ gauge g) :
    ∃ f g : {f : F // C.z f = z}, gauge f ≠ gauge g ∧
      (C.q0 f.val = C.q0 g.val ∨ C.q0 f.val = C.q1 g.val ∨
       C.q1 f.val = C.q0 g.val ∨ C.q1 f.val = C.q1 g.val) := by
  obtain ⟨f, g, hfg, h | h | h | h⟩ := unequal_gauges_have_shared_endpoint
    (zLinkGraph C z) hconn (zFaceEndpoint0 C z) (zFaceEndpoint1 C z)
    (zLink_edge_covered C z) gauge hne
  · exact ⟨f, g, hfg, Or.inl (congrArg Subtype.val h)⟩
  · exact ⟨f, g, hfg, Or.inr (Or.inl (congrArg Subtype.val h))⟩
  · exact ⟨f, g, hfg, Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))⟩
  · exact ⟨f, g, hfg, Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))⟩

end FractionalDimension.Subdivision
