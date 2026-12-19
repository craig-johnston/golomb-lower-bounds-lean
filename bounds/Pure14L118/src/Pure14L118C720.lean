import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4419 : Forces 14 118 8 [1,0,5,0,0,0,0,0,0,3,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f1883162882),(2,p 0x366ad45554d13cd1083122082),(2,p 0x1ab5934d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4420 : Forces 14 118 8 [1,7,5,0,0,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2aaa289e58a41842082102),(1666,p 0xaa279a294a)] ?_
  decide +kernel

theorem step4421 : Forces 14 118 8 [1,0,5,7,0,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394818a3162882),(1,p 0xd9ab51555344f18a4122082)] ?_
  decide +kernel

theorem step4422 : Forces 14 118 8 [1,0,5,0,7,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 10004 [(122,p 0x1b356a36baaa90628f1883162882),(61,p 0x1b356a36baaa90628d1883162882),(122,p 0x1b356a36baa990628d1883162882),(610,p 0x1b356a36aaa890628d1883162882),(244,p 0x1b356a2aaa288e628b10830e1882),(670,p 0x44f18c60a1082),(183,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10312 : Forces 14 118 9 [1,0,5,0,0,7,0,0,0,3,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step36779 : Forces 14 118 11 [1,8,5,0,0,7,0,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step36780 : Forces 14 118 11 [1,8,5,10,0,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 9998 [(391,p 0x6cd5a8daea9473111ca40c51862883142),(107,p 0x1b356a36aa641cc3c62902946),(748,p 0xd9ab51555320e61e3148),(106,p 0xd9ab5155511ce61e3148),(143,p 0xaa239ce)] ?_
  decide +kernel

theorem step69775 : Forces 14 118 12 [1,8,5,0,10,7,0,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69776 : Forces 14 118 12 [1,8,5,11,10,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step116231 : Forces 14 118 13 [1,8,5,0,10,7,11,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116232 : Forces 14 118 13 [1,8,5,12,10,7,11,0,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step178038 : Forces 14 118 16 [1,8,5,0,10,7,11,12,0,3,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178039 : Forces 14 118 16 [1,8,5,15,10,7,11,12,0,3,0,4,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step178040 : Forces 14 118 16 [1,8,5,0,10,7,11,12,15,3,0,4,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step178041 : Forces 14 118 16 [1,8,5,0,10,7,11,12,0,3,15,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step169051 : Forces 14 118 15 [1,8,5,0,10,7,11,12,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step178038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178040⟩, True.intro⟩, step178041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151755 : Forces 14 118 14 [1,8,5,0,10,7,11,12,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step169051
  decide +kernel

theorem step116233 : Forces 14 118 13 [1,8,5,0,10,7,11,12,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step151755
  decide +kernel

theorem step116234 : Forces 14 118 13 [1,8,5,0,10,7,11,0,12,3,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab497290712830841478c41852082902),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step116235 : Forces 14 118 13 [1,8,5,0,10,7,11,0,0,3,12,4,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step69777 : Forces 14 118 12 [1,8,5,0,10,7,11,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116233⟩, step116234⟩, True.intro⟩, step116235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116236 : Forces 14 118 13 [1,8,5,0,10,7,0,11,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116237 : Forces 14 118 13 [1,8,5,12,10,7,0,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step178042 : Forces 14 118 16 [1,8,5,0,10,7,12,11,0,3,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178043 : Forces 14 118 16 [1,8,5,15,10,7,12,11,0,3,0,4,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step178044 : Forces 14 118 16 [1,8,5,0,10,7,12,11,15,3,0,4,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step178045 : Forces 14 118 16 [1,8,5,0,10,7,12,11,0,3,15,4,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step169052 : Forces 14 118 15 [1,8,5,0,10,7,12,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step178042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178044⟩, True.intro⟩, step178045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151756 : Forces 14 118 14 [1,8,5,0,10,7,12,11,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step169052
  decide +kernel

theorem step116238 : Forces 14 118 13 [1,8,5,0,10,7,12,11,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step151756
  decide +kernel

theorem step116239 : Forces 14 118 13 [1,8,5,0,10,7,0,11,12,3,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step116240 : Forces 14 118 13 [1,8,5,0,10,7,0,11,0,3,12,4,2] [] Required := by
  refine priced 9998 [(204,p 0x6cd4a0a92730839478c41862083102),(612,p 0x5ca4a0990730839468a41852082902),(1837,p 0x992940839c2108)] ?_
  decide +kernel

theorem step69778 : Forces 14 118 12 [1,8,5,0,10,7,0,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116237⟩, True.intro⟩, True.intro⟩, step116238⟩, True.intro⟩, step116239⟩, True.intro⟩, step116240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69779 : Forces 14 118 12 [1,8,5,0,10,7,0,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69780 : Forces 14 118 12 [1,8,5,0,10,7,0,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step36781 : Forces 14 118 11 [1,8,5,0,10,7,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69776⟩, True.intro⟩, True.intro⟩, step69777⟩, step69778⟩, step69779⟩, True.intro⟩, step69780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69781 : Forces 14 118 12 [1,8,5,0,0,7,10,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69782 : Forces 14 118 12 [1,8,5,11,0,7,10,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(61,p 0x366ad46d529071483111ca40e51862883142),(60,p 0x366ad46d529071083111ca40c51852882942),(121,p 0x366ad45d529071083111ca40c51852882942),(61,p 0x366ad45d5290710830f1ca40c51852882942),(1030,p 0xd9ab51754a41c420c3c62902946),(61,p 0xd9ab51754841c420c3c62902946)] ?_
  decide +kernel

theorem step116241 : Forces 14 118 13 [1,8,5,0,11,7,10,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116242 : Forces 14 118 13 [1,8,5,12,11,7,10,0,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step178046 : Forces 14 118 16 [1,8,5,0,11,7,10,12,0,3,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178047 : Forces 14 118 16 [1,8,5,15,11,7,10,12,0,3,0,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step178048 : Forces 14 118 16 [1,8,5,0,11,7,10,12,15,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step178049 : Forces 14 118 16 [1,8,5,0,11,7,10,12,0,3,15,4,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step169053 : Forces 14 118 15 [1,8,5,0,11,7,10,12,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step178046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178048⟩, True.intro⟩, step178049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151757 : Forces 14 118 14 [1,8,5,0,11,7,10,12,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step169053
  decide +kernel

theorem step116243 : Forces 14 118 13 [1,8,5,0,11,7,10,12,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step151757
  decide +kernel

theorem step116244 : Forces 14 118 13 [1,8,5,0,11,7,10,0,12,3,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step116245 : Forces 14 118 13 [1,8,5,0,11,7,10,0,0,3,12,4,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step69783 : Forces 14 118 12 [1,8,5,0,11,7,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116243⟩, step116244⟩, True.intro⟩, step116245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116246 : Forces 14 118 13 [1,8,5,0,0,7,10,11,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116247 : Forces 14 118 13 [1,8,5,12,0,7,10,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step178050 : Forces 14 118 16 [1,8,5,0,12,7,10,11,0,3,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178051 : Forces 14 118 16 [1,8,5,15,12,7,10,11,0,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step178052 : Forces 14 118 16 [1,8,5,0,12,7,10,11,15,3,0,4,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step178053 : Forces 14 118 16 [1,8,5,0,12,7,10,11,0,3,15,4,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step169054 : Forces 14 118 15 [1,8,5,0,12,7,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step178050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178052⟩, True.intro⟩, step178053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151758 : Forces 14 118 14 [1,8,5,0,12,7,10,11,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step169054
  decide +kernel

theorem step116248 : Forces 14 118 13 [1,8,5,0,12,7,10,11,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step151758
  decide +kernel

theorem step116249 : Forces 14 118 13 [1,8,5,0,0,7,10,11,12,3,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d682278c41852082902),(370,p 0x366ad42d691e58841842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step116250 : Forces 14 118 13 [1,8,5,0,0,7,10,11,0,3,12,4,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step69784 : Forces 14 118 12 [1,8,5,0,0,7,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116247⟩, step116248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116249⟩, True.intro⟩, step116250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69785 : Forces 14 118 12 [1,8,5,0,0,7,10,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69786 : Forces 14 118 12 [1,8,5,0,0,7,10,0,0,3,11,4,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step36782 : Forces 14 118 11 [1,8,5,0,0,7,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69782⟩, step69783⟩, True.intro⟩, True.intro⟩, step69784⟩, step69785⟩, True.intro⟩, step69786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69787 : Forces 14 118 12 [1,8,5,0,0,7,0,10,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69788 : Forces 14 118 12 [1,8,5,11,0,7,0,10,0,3,0,4,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step116251 : Forces 14 118 13 [1,8,5,0,11,7,0,10,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116252 : Forces 14 118 13 [1,8,5,12,11,7,0,10,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178054 : Forces 14 118 16 [1,8,5,0,11,7,12,10,0,3,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178055 : Forces 14 118 16 [1,8,5,15,11,7,12,10,0,3,0,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step178056 : Forces 14 118 16 [1,8,5,0,11,7,12,10,15,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step178057 : Forces 14 118 16 [1,8,5,0,11,7,12,10,0,3,15,4,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step169055 : Forces 14 118 15 [1,8,5,0,11,7,12,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step178054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178056⟩, True.intro⟩, step178057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151759 : Forces 14 118 14 [1,8,5,0,11,7,12,10,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step169055
  decide +kernel

theorem step116253 : Forces 14 118 13 [1,8,5,0,11,7,12,10,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step151759
  decide +kernel

theorem step116254 : Forces 14 118 13 [1,8,5,0,11,7,0,10,12,3,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step116255 : Forces 14 118 13 [1,8,5,0,11,7,0,10,0,3,12,4,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step69789 : Forces 14 118 12 [1,8,5,0,11,7,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116252⟩, True.intro⟩, True.intro⟩, step116253⟩, True.intro⟩, step116254⟩, True.intro⟩, step116255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116256 : Forces 14 118 13 [1,8,5,0,0,7,11,10,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116257 : Forces 14 118 13 [1,8,5,12,0,7,11,10,0,3,0,4,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab515292814938f18a40a51852882942),(1334,p 0x1b356a2a525025271e3148),(666,p 0xa4a4294a)] ?_
  decide +kernel

theorem step178058 : Forces 14 118 16 [1,8,5,0,12,7,11,10,0,3,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178059 : Forces 14 118 16 [1,8,5,15,12,7,11,10,0,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step178060 : Forces 14 118 16 [1,8,5,0,12,7,11,10,15,3,0,4,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step178061 : Forces 14 118 16 [1,8,5,0,12,7,11,10,0,3,15,4,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step169056 : Forces 14 118 15 [1,8,5,0,12,7,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step178058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178060⟩, True.intro⟩, step178061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151760 : Forces 14 118 14 [1,8,5,0,12,7,11,10,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step169056
  decide +kernel

theorem step116258 : Forces 14 118 13 [1,8,5,0,12,7,11,10,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step151760
  decide +kernel

theorem step116259 : Forces 14 118 13 [1,8,5,0,0,7,11,10,12,3,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d682278c41852082902),(370,p 0x366ad42d691e58841842082102),(370,p 0x294a)] ?_
  decide +kernel

theorem step116260 : Forces 14 118 13 [1,8,5,0,0,7,11,10,0,3,12,4,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step69790 : Forces 14 118 12 [1,8,5,0,0,7,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116257⟩, step116258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116259⟩, True.intro⟩, step116260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69791 : Forces 14 118 12 [1,8,5,0,0,7,0,10,11,3,0,4,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step69792 : Forces 14 118 12 [1,8,5,0,0,7,0,10,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step36783 : Forces 14 118 11 [1,8,5,0,0,7,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69788⟩, step69789⟩, True.intro⟩, step69790⟩, True.intro⟩, step69791⟩, True.intro⟩, step69792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36784 : Forces 14 118 11 [1,8,5,0,0,7,0,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36785 : Forces 14 118 11 [1,8,5,0,0,7,0,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step19450 : Forces 14 118 10 [1,8,5,0,0,7,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36780⟩, step36781⟩, True.intro⟩, step36782⟩, step36783⟩, step36784⟩, True.intro⟩, step36785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10313 : Forces 14 118 9 [1,8,5,0,0,7,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19450
  decide +kernel

theorem step10314 : Forces 14 118 9 [1,0,5,8,0,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step10315 : Forces 14 118 9 [1,0,5,0,8,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab51b65528e610728f1c831a3082),(1,p 0xd9ab51555120e60e728b10830e1882)] ?_
  decide +kernel

theorem step10316 : Forces 14 118 9 [1,0,5,0,0,7,8,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554841c420c3cb1483122082),(333,p 0xd9ab51554841c420c3c910830e1882)] ?_
  decide +kernel

theorem step19451 : Forces 14 118 10 [1,0,5,0,0,7,0,8,0,3,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step69793 : Forces 14 118 12 [1,9,5,0,0,7,0,8,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69794 : Forces 14 118 12 [1,9,5,11,0,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step116261 : Forces 14 118 13 [1,9,5,0,11,7,0,8,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116262 : Forces 14 118 13 [1,9,5,12,11,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151761 : Forces 14 118 14 [1,9,5,0,11,7,12,8,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151762 : Forces 14 118 14 [1,9,5,13,11,7,12,8,0,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step151763 : Forces 14 118 14 [1,9,5,0,11,7,12,8,13,3,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a078c41852082902),(1,p 0x1b356a1ab48b5a068a41852082902)] ?_
  decide +kernel

theorem step151764 : Forces 14 118 14 [1,9,5,0,11,7,12,8,0,3,13,4,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step116263 : Forces 14 118 13 [1,9,5,0,11,7,12,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151763⟩, True.intro⟩, step151764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116264 : Forces 14 118 13 [1,9,5,0,11,7,0,8,12,3,0,4,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116265 : Forces 14 118 13 [1,9,5,0,11,7,0,8,0,3,12,4,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step69795 : Forces 14 118 12 [1,9,5,0,11,7,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116262⟩, True.intro⟩, True.intro⟩, step116263⟩, True.intro⟩, step116264⟩, True.intro⟩, step116265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69796 : Forces 14 118 12 [1,9,5,0,0,7,11,8,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272268a41842082102)] ?_
  decide +kernel

theorem step69797 : Forces 14 118 12 [1,9,5,0,0,7,0,8,11,3,0,4,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69798 : Forces 14 118 12 [1,9,5,0,0,7,0,8,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step36786 : Forces 14 118 11 [1,9,5,0,0,7,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69794⟩, step69795⟩, True.intro⟩, step69796⟩, True.intro⟩, step69797⟩, True.intro⟩, step69798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19452 : Forces 14 118 10 [1,9,5,0,0,7,0,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step36786
  decide +kernel

theorem step19453 : Forces 14 118 10 [1,0,5,9,0,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 100 [(1,p 0x6cd5a8d98941528e622394818a31a3082),(1,p 0x6cd5a8d96941528e622394818a3162882),(3,p 0x6cd5a8d96941524e622394818a3162882),(1,p 0x6cd5a8d94941524e622394818a3162882),(1,p 0x6cd5a8d94941520e622314814a3122082),(1,p 0x6cd5a8b94941520e622314814a3122082),(3,p 0x366ad454a4a0890730f14a4122082),(1,p 0x366ad454a4a0890730f14a40e1882),(2,p 0x39ce14a50a1082),(6,p 0xa1082)] ?_
  decide +kernel

theorem step19454 : Forces 14 118 10 [1,0,5,0,9,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 10003 [(385,p 0x6cd5a8d9a941528e61272911c831a3082),(64,p 0x6cd5a8d9a941524e610728d1883162882),(320,p 0x6cd5a8a94941320e610728d1483122082),(449,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step19455 : Forces 14 118 10 [1,0,5,0,0,7,9,8,0,3,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a8b94940a49c4a4c44d1483122082),(769,p 0x366ad454a4a04a4e3cd1083122082),(385,p 0x14a50a1082)] ?_
  decide +kernel

theorem step19456 : Forces 14 118 10 [1,0,5,0,0,7,0,8,9,3,0,4,2] [] Required := by
  refine priced 10004 [(62,p 0x6cd5a86ad235683659cc55120831a3082),(154,p 0x6cd5a86ad235682a51cc44f1883162882),(525,p 0x6cd5a86ad22d682a49cc44f1883162882),(154,p 0x6cd5a86ad22d682a49cc44d1883122082),(62,p 0x1b356a2a49cc34b1083122082)] ?_
  decide +kernel

theorem step19457 : Forces 14 118 10 [1,0,5,0,0,7,0,8,0,3,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10317 : Forces 14 118 9 [1,0,5,0,0,7,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step19451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19452⟩, True.intro⟩, step19453⟩, step19454⟩, True.intro⟩, step19455⟩, True.intro⟩, step19456⟩, True.intro⟩, step19457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10318 : Forces 14 118 9 [1,0,5,0,0,7,0,0,8,3,0,4,2] [] Required := by
  refine priced 61 [(1,p 0xd9ab50d5a4baa51cc44f1883162882),(4,p 0xd9ab50d5a4baa49cc44f1883162882),(1,p 0xd9ab50d5a4baa49cc44b1483122082)] ?_
  decide +kernel

theorem step10319 : Forces 14 118 9 [1,0,5,0,0,7,0,0,0,3,8,4,2] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4423 : Forces 14 118 8 [1,0,5,0,0,7,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step10312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10313⟩, True.intro⟩, step10314⟩, step10315⟩, True.intro⟩, step10316⟩, step10317⟩, step10318⟩, True.intro⟩, step10319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10320 : Forces 14 118 9 [1,0,5,0,0,0,7,0,0,3,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10321 : Forces 14 118 9 [1,8,5,0,0,0,7,0,0,3,0,4,2] [] Required := by
  refine priced 10000 [(345,p 0xd9ab51b54a41c9a278c41852082902),(689,p 0xd9ab51754a41c89e58a41842082102),(345,p 0xd9ab51554941c89e58a41842082102),(1035,p 0x1a294a),(345,p 0x318c)] ?_
  decide +kernel

theorem step10322 : Forces 14 118 9 [1,0,5,8,0,0,7,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394818a3162882),(1,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step10323 : Forces 14 118 9 [1,0,5,0,8,0,7,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(159,p 0xd9ab51b5ca41ca90628f1883162882),(317,p 0xd9ab51b54a41c990628f1883162882),(159,p 0xd9ab51b54a41c890628d1883162882),(317,p 0xd9ab51754a41c890628d1483122082),(318,p 0xd9ab51554841c88e628b10830e1882)] ?_
  decide +kernel

theorem step10324 : Forces 14 118 9 [1,0,5,0,0,8,7,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554841c420c3cb1483122082),(333,p 0xd9ab51554841c420c3c910830e1882)] ?_
  decide +kernel

theorem step10325 : Forces 14 118 9 [1,0,5,0,0,0,7,8,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab515292814939144b1483122082)] ?_
  decide +kernel

theorem step10326 : Forces 14 118 9 [1,0,5,0,0,0,7,0,8,3,0,4,2] [] Required := by
  refine priced 10000 [(843,p 0xd9ab50d5a4b94839344f1883162882),(121,p 0xd9ab50d5a4b9483933cb1083122082),(120,p 0x356b26420e3cd10840e1882)] ?_
  decide +kernel

theorem step10327 : Forces 14 118 9 [1,0,5,0,0,0,7,0,0,3,8,4,2] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f1883162882),(2,p 0x2aa9283913cd1083122082),(2,p 0x9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4424 : Forces 14 118 8 [1,0,5,0,0,0,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step10320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10321⟩, True.intro⟩, step10322⟩, step10323⟩, step10324⟩, True.intro⟩, step10325⟩, step10326⟩, True.intro⟩, step10327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4425 : Forces 14 118 8 [1,0,5,0,0,0,0,7,0,3,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0x1b356a365a5055544d1883162882),(294,p 0x1b356a2e525055144d1483122082),(294,p 0x1b356a2a52504d13cb1483122082),(295,p 0x1b356a2a52504513cb1483122082),(588,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step4426 : Forces 14 118 8 [1,0,5,0,0,0,0,0,7,3,0,4,2] [] Required := by
  refine priced 10000 [(120,p 0x1b356a1ab49755544f1883162882),(723,p 0x1b356a1ab49755344f1883162882),(121,p 0x1b356a1ab4975533cb1083122082),(120,p 0x6ad64d13cd10840e1882)] ?_
  decide +kernel

theorem step4427 : Forces 14 118 8 [1,0,5,0,0,0,0,0,0,3,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6d755344f1883162882),(2,p 0x5554d13cd1083122082),(2,p 0x134d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2015 : Forces 14 118 7 [1,0,5,0,0,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step4419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4420⟩, True.intro⟩, step4421⟩, step4422⟩, step4423⟩, step4424⟩, step4425⟩, step4426⟩, True.intro⟩, step4427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1124 : Forces 14 118 6 [1,0,5,0,0,0,0,0,0,3,0,4,2] [] Required := by
  refine advance 11 13 ?_ step2015
  decide +kernel

theorem step1125 : Forces 14 118 6 [1,0,0,5,0,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d75534472906962882),(1,p 0x366ad45554d13c62904922082),(1,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
