import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5650 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12920 : Forces 15 137 12 [1,3,10,0,0,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step12921 : Forces 15 137 12 [1,3,10,11,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d45cb4a0a92731118a40c51862883142),(1429,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step23280 : Forces 15 137 13 [1,3,10,0,11,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step23281 : Forces 15 137 13 [1,3,10,12,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step23282 : Forces 15 137 13 [1,3,10,0,11,9,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(351,p 0x3ae9cb5172d2814938a49878c41862083102),(526,p 0x3ae9cb5172d2814938949868a41852082902),(527,p 0xeae5ad45494a02108),(175,p 0xe96b5894a42108)] ?_
  decide +kernel

theorem step23283 : Forces 15 137 13 [1,3,10,0,11,9,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step23284 : Forces 15 137 13 [1,3,10,0,11,9,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step23285 : Forces 15 137 13 [1,3,10,0,11,9,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 9999 [(714,p 0x3a72d45ca4a0990730839468a41852082902),(1429,p 0xb5ac992940839c2108),(714,p 0xb5ac992940739c2108),(1429,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step12922 : Forces 15 137 12 [1,3,10,0,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step23280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23281⟩, True.intro⟩, True.intro⟩, step23282⟩, True.intro⟩, step23283⟩, True.intro⟩, step23284⟩, step23285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12923 : Forces 15 137 12 [1,3,10,0,0,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0524e25262278c41852082902),(416,p 0xeba72d45cb4a0524e25262268a41852082902),(834,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step12924 : Forces 15 137 12 [1,3,10,0,0,9,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 9997 [(274,p 0xeba72d4396918b41728e62678c41862083102),(342,p 0xeba72d4316916b41528e62268c41862083102),(69,p 0x7592d6a16b49320e61a58841842082102),(68,p 0x3ac96b5111ce61a58841842082102),(822,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step12925 : Forces 15 137 12 [1,3,10,0,0,9,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step12926 : Forces 15 137 12 [1,3,10,0,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step5651 : Forces 15 137 11 [1,3,10,0,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12921⟩, step12922⟩, True.intro⟩, step12923⟩, True.intro⟩, step12924⟩, True.intro⟩, step12925⟩, step12926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12927 : Forces 15 137 12 [1,3,0,10,0,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12928 : Forces 15 137 12 [1,3,11,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d45cb4a0a92731118a40c51862883142),(1429,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step12929 : Forces 15 137 12 [1,3,0,10,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0xeba72d464b4a0a94730939441c834618830c2),(114,p 0xeba72d464b4a0a92730839439c834618830c2),(340,p 0xeba72d464b4a0a92730839439c834518828c2),(114,p 0x75d396a325a5054939841ca34518828c2)] ?_
  decide +kernel

theorem step12930 : Forces 15 137 12 [1,3,0,10,0,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(741,p 0xeba72d45cb4a0524e29262239482c518828c2),(123,p 0xeba72d45ca4a0524e25262239482c518828c2),(124,p 0x75d316a2a525025271e314824418820c2),(247,p 0x3ac96b51529281a294824418820c2)] ?_
  decide +kernel

theorem step23286 : Forces 15 137 13 [1,3,0,10,0,9,0,6,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step23287 : Forces 15 137 13 [1,3,12,10,0,9,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step23288 : Forces 15 137 13 [1,3,0,10,12,9,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb48c5a0a94730939441c834618830c2),(222,p 0x7572d6a2239cc24418820c2),(222,p 0x1d2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step23289 : Forces 15 137 13 [1,3,0,10,0,9,12,6,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(690,p 0x1d74e5a862d22d6822394834518828c2),(344,p 0xeba5ad42d691e314824418820c2),(173,p 0x7572d6a1a314824418820c2)] ?_
  decide +kernel

theorem step23290 : Forces 15 137 13 [1,3,0,10,0,9,0,6,11,8,12,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e62c731439891cc4172ce626414834618830c2),(416,p 0x1d398b1cc51524e622314834518828c2),(417,p 0xe9ac59320e61a314824418820c2)] ?_
  decide +kernel

theorem step23291 : Forces 15 137 13 [1,3,0,10,0,9,0,6,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12931 : Forces 15 137 12 [1,3,0,10,0,9,0,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step23286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23287⟩, True.intro⟩, step23288⟩, True.intro⟩, step23289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23290⟩, step23291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12932 : Forces 15 137 12 [1,3,0,10,0,9,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0xe9cc58e628b96941524e62239482c518828c2),(1,p 0x74e62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step23292 : Forces 15 137 13 [1,3,0,10,0,9,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23293 : Forces 15 137 13 [1,3,12,10,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23294 : Forces 15 137 13 [1,3,0,10,12,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23295 : Forces 15 137 13 [1,3,0,10,0,9,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23296 : Forces 15 137 13 [1,3,0,10,0,9,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23297 : Forces 15 137 13 [1,3,0,10,0,9,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12933 : Forces 15 137 12 [1,3,0,10,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step23292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23293⟩, True.intro⟩, step23294⟩, True.intro⟩, step23295⟩, True.intro⟩, step23296⟩, True.intro⟩, step23297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5652 : Forces 15 137 11 [1,3,0,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12928⟩, True.intro⟩, step12929⟩, True.intro⟩, step12930⟩, True.intro⟩, step12931⟩, True.intro⟩, step12932⟩, step12933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12934 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23298 : Forces 15 137 13 [1,3,11,0,10,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step23299 : Forces 15 137 13 [1,3,11,12,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step23300 : Forces 15 137 13 [1,3,11,0,10,9,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(351,p 0x3ae9cb5172d2814938a49878c41862083102),(526,p 0x3ae9cb5172d2814938949868a41852082902),(527,p 0xeae5ad45494a02108),(175,p 0xe96b5894a42108)] ?_
  decide +kernel

theorem step23301 : Forces 15 137 13 [1,3,11,0,10,9,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a1cb48c5a0b94730939478c41862083102),(615,p 0x75d396a18b48b5a0a94730939468c41862083102),(308,p 0xeae5ad44473982108),(308,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step23302 : Forces 15 137 13 [1,3,11,0,10,9,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step23303 : Forces 15 137 13 [1,3,11,0,10,9,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12935 : Forces 15 137 12 [1,3,11,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step23298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23299⟩, True.intro⟩, True.intro⟩, step23300⟩, True.intro⟩, step23301⟩, True.intro⟩, step23302⟩, step23303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12936 : Forces 15 137 12 [1,3,0,11,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0xeba72d464b4a0a94730939441c834618830c2),(114,p 0xeba72d464b4a0a92730839439c834618830c2),(340,p 0xeba72d464b4a0a92730839439c834518828c2),(114,p 0x75d396a325a5054939841ca34518828c2)] ?_
  decide +kernel

theorem step23304 : Forces 15 137 13 [1,3,0,0,10,9,11,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step23305 : Forces 15 137 13 [1,3,12,0,10,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(351,p 0x3ae9cb5172d2814938a49878c41862083102),(526,p 0x3ae9cb5172d2814938949868a41852082902),(527,p 0xeae5ad45494a02108),(175,p 0xe96b5894a42108)] ?_
  decide +kernel

theorem step23306 : Forces 15 137 13 [1,3,0,12,10,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c96940a49c4a4c34518828c2),(434,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step23307 : Forces 15 137 13 [1,3,0,0,10,9,11,6,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step23308 : Forces 15 137 13 [1,3,0,0,10,9,11,6,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step23309 : Forces 15 137 13 [1,3,0,0,10,9,11,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12937 : Forces 15 137 12 [1,3,0,0,10,9,11,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step23304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23305⟩, step23306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23307⟩, True.intro⟩, step23308⟩, step23309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12938 : Forces 15 137 12 [1,3,0,0,10,9,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step12939 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step23310 : Forces 15 137 13 [1,3,0,0,10,9,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23311 : Forces 15 137 13 [1,3,12,0,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23312 : Forces 15 137 13 [1,3,0,12,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23313 : Forces 15 137 13 [1,3,0,0,10,9,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23314 : Forces 15 137 13 [1,3,0,0,10,9,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23315 : Forces 15 137 13 [1,3,0,0,10,9,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12940 : Forces 15 137 12 [1,3,0,0,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step23310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23311⟩, step23312⟩, True.intro⟩, True.intro⟩, step23313⟩, True.intro⟩, step23314⟩, True.intro⟩, step23315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5653 : Forces 15 137 11 [1,3,0,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12935⟩, step12936⟩, True.intro⟩, True.intro⟩, step12937⟩, True.intro⟩, step12938⟩, True.intro⟩, step12939⟩, step12940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12941 : Forces 15 137 12 [1,3,0,0,0,9,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step12942 : Forces 15 137 12 [1,3,11,0,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0524e25262278c41852082902),(416,p 0xeba72d45cb4a0524e25262268a41852082902),(834,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step12943 : Forces 15 137 12 [1,3,0,11,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(741,p 0xeba72d45cb4a0524e29262239482c518828c2),(123,p 0xeba72d45ca4a0524e25262239482c518828c2),(124,p 0x75d316a2a525025271e314824418820c2),(247,p 0x3ac96b51529281a294824418820c2)] ?_
  decide +kernel

theorem step12944 : Forces 15 137 12 [1,3,0,0,11,9,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x75d396a2e5a50292712930f2c518828c2),(477,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step12945 : Forces 15 137 12 [1,3,0,0,0,9,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step12946 : Forces 15 137 12 [1,3,0,0,0,9,10,6,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step12947 : Forces 15 137 12 [1,3,0,0,0,9,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 13 16 ?_
  decide +kernel

theorem step5654 : Forces 15 137 11 [1,3,0,0,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12942⟩, step12943⟩, step12944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12945⟩, True.intro⟩, step12946⟩, step12947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12948 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step12949 : Forces 15 137 12 [1,3,11,0,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(274,p 0xeba72d4396918b41728e62678c41862083102),(342,p 0xeba72d4316916b41528e62268c41862083102),(69,p 0x7592d6a16b49320e61a58841842082102),(68,p 0x3ac96b5111ce61a58841842082102),(822,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step12950 : Forces 15 137 12 [1,3,0,11,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 102 [(4,p 0xeba72d439691cb41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(6,p 0x3ac96b51320e61a314824418820c2),(1,p 0x3ab96b5111ce61a294824418820c2)] ?_
  decide +kernel

theorem step12951 : Forces 15 137 12 [1,3,0,0,11,9,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 9999 [(344,p 0xeba72d439691ab41728e614729134618830c2),(137,p 0xeba72d4396918b41528e612729134618830c2),(69,p 0xeba72d42d6916b41528e612729134618830c2),(137,p 0xeba72d42d6916b41528e612728f34618830c2),(516,p 0x1d2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step12952 : Forces 15 137 12 [1,3,0,0,0,9,11,6,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step12953 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,8,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step12954 : Forces 15 137 12 [1,3,0,0,0,9,0,6,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5655 : Forces 15 137 11 [1,3,0,0,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12949⟩, step12950⟩, step12951⟩, True.intro⟩, step12952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12953⟩, step12954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5656 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step12955 : Forces 15 137 12 [1,3,0,0,0,9,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12956 : Forces 15 137 12 [1,3,11,0,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23316 : Forces 15 137 13 [1,3,0,11,0,9,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23317 : Forces 15 137 13 [1,3,12,11,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31794 : Forces 15 137 14 [1,3,0,11,12,9,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31795 : Forces 15 137 14 [1,3,13,11,12,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31796 : Forces 15 137 14 [1,3,0,11,12,9,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c524c34518828c2)] ?_
  decide +kernel

theorem step31797 : Forces 15 137 14 [1,3,0,11,12,9,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31798 : Forces 15 137 14 [1,3,0,11,12,9,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step23318 : Forces 15 137 13 [1,3,0,11,12,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31796⟩, True.intro⟩, step31797⟩, True.intro⟩, step31798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31799 : Forces 15 137 14 [1,3,0,11,0,9,12,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31800 : Forces 15 137 14 [1,3,13,11,0,9,12,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31801 : Forces 15 137 14 [1,3,0,11,13,9,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c524c34518828c2)] ?_
  decide +kernel

theorem step31802 : Forces 15 137 14 [1,3,0,11,0,9,12,6,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step31803 : Forces 15 137 14 [1,3,0,11,0,9,12,6,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step23319 : Forces 15 137 13 [1,3,0,11,0,9,12,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31800⟩, True.intro⟩, step31801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31802⟩, True.intro⟩, step31803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31804 : Forces 15 137 14 [1,3,0,11,0,9,0,6,12,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31805 : Forces 15 137 14 [1,3,13,11,0,9,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step36706 : Forces 15 137 15 [1,3,0,11,13,9,0,6,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step36707 : Forces 15 137 15 [1,3,14,11,13,9,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36708 : Forces 15 137 15 [1,3,0,11,13,9,14,6,12,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36709 : Forces 15 137 15 [1,3,0,11,13,9,0,6,12,8,14,10,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step31806 : Forces 15 137 14 [1,3,0,11,13,9,0,6,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36710 : Forces 15 137 15 [1,3,0,11,0,9,13,6,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36711 : Forces 15 137 15 [1,3,14,11,0,9,13,6,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36712 : Forces 15 137 15 [1,3,0,11,14,9,13,6,12,8,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0xe9cb50e5a462d034618830c2),(666,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step36713 : Forces 15 137 15 [1,3,0,11,0,9,13,6,12,8,14,10,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step31807 : Forces 15 137 14 [1,3,0,11,0,9,13,6,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36711⟩, True.intro⟩, step36712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31808 : Forces 15 137 14 [1,3,0,11,0,9,0,6,12,8,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23320 : Forces 15 137 13 [1,3,0,11,0,9,0,6,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31805⟩, True.intro⟩, step31806⟩, True.intro⟩, step31807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23321 : Forces 15 137 13 [1,3,0,11,0,9,0,6,0,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12957 : Forces 15 137 12 [1,3,0,11,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step23316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23317⟩, True.intro⟩, step23318⟩, True.intro⟩, step23319⟩, True.intro⟩, step23320⟩, True.intro⟩, step23321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23322 : Forces 15 137 13 [1,3,0,0,11,9,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23323 : Forces 15 137 13 [1,3,12,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23324 : Forces 15 137 13 [1,3,0,12,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step31809 : Forces 15 137 14 [1,3,0,0,11,9,12,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31810 : Forces 15 137 14 [1,3,13,0,11,9,12,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31811 : Forces 15 137 14 [1,3,0,13,11,9,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c524c34518828c2)] ?_
  decide +kernel

theorem step31812 : Forces 15 137 14 [1,3,0,0,11,9,12,6,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step31813 : Forces 15 137 14 [1,3,0,0,11,9,12,6,0,8,13,10,5,2] [] Required := by
  refine collision 4 8 9 14 38 ?_
  decide +kernel

theorem step23325 : Forces 15 137 13 [1,3,0,0,11,9,12,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31810⟩, step31811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31812⟩, True.intro⟩, step31813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23326 : Forces 15 137 13 [1,3,0,0,11,9,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step23327 : Forces 15 137 13 [1,3,0,0,11,9,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step12958 : Forces 15 137 12 [1,3,0,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step23322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23323⟩, step23324⟩, True.intro⟩, True.intro⟩, step23325⟩, True.intro⟩, step23326⟩, True.intro⟩, step23327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12959 : Forces 15 137 12 [1,3,0,0,0,9,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step12960 : Forces 15 137 12 [1,3,0,0,0,9,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step12961 : Forces 15 137 12 [1,3,0,0,0,9,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5657 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12956⟩, step12957⟩, step12958⟩, True.intro⟩, step12959⟩, True.intro⟩, step12960⟩, True.intro⟩, step12961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2476 : Forces 15 137 10 [1,3,0,0,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5651⟩, step5652⟩, step5653⟩, True.intro⟩, step5654⟩, True.intro⟩, step5655⟩, True.intro⟩, step5656⟩, step5657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5658 : Forces 15 137 11 [1,3,0,0,0,0,9,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d2814939344f34518828c2),(2,p 0x3ae96b51729281293913cd24418820c2),(2,p 0x74b5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step5659 : Forces 15 137 11 [1,3,10,0,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(211,p 0x1d74e5a8b96940a49c9a278a41852082902),(421,p 0x1d74e5a8b96940a49c9a268a41852082902),(210,p 0x1d74e5a8b94940a49c9a268a41852082902),(421,p 0x1d64b5a8a94940949c89e58841842082102),(105,p 0xe96b5894a47962108),(421,p 0x325ad625291a294a)] ?_
  decide +kernel

theorem step5660 : Forces 15 137 11 [1,3,0,10,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x1d74e5a8c96940a49caa241482c518828c2),(702,p 0x1d74e5a8b96940a49c9a239482c518828c2),(351,p 0x1d64b5a8a94940949c89a294824418820c2),(351,p 0xc630318c)] ?_
  decide +kernel

theorem step5661 : Forces 15 137 11 [1,3,0,0,10,0,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step5662 : Forces 15 137 11 [1,3,0,0,0,10,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c524c44f2c518828c2),(477,p 0x74b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step5663 : Forces 15 137 11 [1,3,0,0,0,0,9,6,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step5664 : Forces 15 137 11 [1,3,0,0,0,0,9,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814939344d2c518828c2)] ?_
  decide +kernel

theorem step5665 : Forces 15 137 11 [1,3,0,0,0,0,9,6,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 11 13 15 ?_
  decide +kernel

theorem step2477 : Forces 15 137 10 [1,3,0,0,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5659⟩, step5660⟩, step5661⟩, step5662⟩, True.intro⟩, True.intro⟩, step5663⟩, True.intro⟩, step5664⟩, step5665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2478 : Forces 15 137 10 [1,3,0,0,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(42,p 0x3ae9cb50e5a472d05d54d134618830c2),(464,p 0x3ae9cb50e5a462d05d54d134618830c2),(85,p 0x3ae9cb50c5a45ad055344d2c518828c2),(337,p 0xeb25ad44cf34b24418820c2),(85,p 0x3a5ad644f34b1c318818c2),(84,p 0x3a5ad644f3491c318818c2),(84,p 0x3a5ad644d2c91c318818c2),(127,p 0x3a5ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step2479 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a5055344d2c518828c2)] ?_
  decide +kernel

end Pure15L137
