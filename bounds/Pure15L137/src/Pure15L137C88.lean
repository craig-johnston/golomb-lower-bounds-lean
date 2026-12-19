import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4746 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step4747 : Forces 15 137 11 [1,3,10,0,6,0,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step4748 : Forces 15 137 11 [1,3,0,10,6,0,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 11 14 16 ?_
  decide +kernel

theorem step4749 : Forces 15 137 11 [1,3,0,0,6,10,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step10519 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10520 : Forces 15 137 12 [1,3,11,0,6,0,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10521 : Forces 15 137 12 [1,3,0,11,6,0,10,0,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(526,p 0x75d31492e520e4c8314398834518828c2),(527,p 0x75b2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10522 : Forces 15 137 12 [1,3,0,0,6,11,10,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(303,p 0x75d39492e520e290612829134618830c2),(303,p 0x75d39492e520e250612828f34618830c2),(152,p 0x1d54a524990838b1c318818c2),(757,p 0x1954a524990838b1c318818c2)] ?_
  decide +kernel

theorem step19900 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19901 : Forces 15 137 13 [1,3,12,0,6,0,10,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19902 : Forces 15 137 13 [1,3,0,12,6,0,10,11,8,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19903 : Forces 15 137 13 [1,3,0,0,6,12,10,11,8,0,0,9,5,2] [] Required := by
  refine priced 9999 [(625,p 0xeba62922d4814a38f2c518828c2),(208,p 0xeb25a92294814a38f2c518828c2),(834,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step19904 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,12,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19905 : Forces 15 137 13 [1,3,0,0,6,0,10,11,8,0,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step10523 : Forces 15 137 12 [1,3,0,0,6,0,10,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19901⟩, step19902⟩, True.intro⟩, step19903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19904⟩, step19905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19906 : Forces 15 137 13 [1,3,0,0,6,0,10,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19907 : Forces 15 137 13 [1,3,12,0,6,0,10,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19908 : Forces 15 137 13 [1,3,0,12,6,0,10,0,8,11,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19909 : Forces 15 137 13 [1,3,0,0,6,12,10,0,8,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step19910 : Forces 15 137 13 [1,3,0,0,6,0,10,12,8,11,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19911 : Forces 15 137 13 [1,3,0,0,6,0,10,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10524 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step19906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19907⟩, step19908⟩, True.intro⟩, step19909⟩, True.intro⟩, step19910⟩, True.intro⟩, True.intro⟩, step19911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10525 : Forces 15 137 12 [1,3,0,0,6,0,10,0,8,0,11,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4750 : Forces 15 137 11 [1,3,0,0,6,0,10,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step10519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10520⟩, step10521⟩, True.intro⟩, step10522⟩, True.intro⟩, step10523⟩, True.intro⟩, step10524⟩, step10525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10526 : Forces 15 137 12 [1,3,0,0,6,0,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step10527 : Forces 15 137 12 [1,3,11,0,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step19912 : Forces 15 137 13 [1,3,0,11,6,0,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step19913 : Forces 15 137 13 [1,3,12,11,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19914 : Forces 15 137 13 [1,3,0,11,6,12,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step30037 : Forces 15 137 14 [1,3,0,11,6,0,12,10,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step30038 : Forces 15 137 14 [1,3,13,11,6,0,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30039 : Forces 15 137 14 [1,3,0,11,6,13,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step30040 : Forces 15 137 14 [1,3,0,11,6,0,12,10,8,13,0,9,5,2] [] Required := by
  refine priced 9996 [(256,p 0xe9cb50e5a462d0549314418834618830c2),(513,p 0xe9cb50c5a45ad04c831439882c518828c2),(769,p 0x2d6b1a318a1c318818c2)] ?_
  decide +kernel

theorem step30041 : Forces 15 137 14 [1,3,0,11,6,0,12,10,8,0,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step19915 : Forces 15 137 13 [1,3,0,11,6,0,12,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step30037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30038⟩, True.intro⟩, True.intro⟩, step30039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30040⟩, step30041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19916 : Forces 15 137 13 [1,3,0,11,6,0,0,10,8,12,0,9,5,2] [] Required := by
  refine priced 10002 [(127,p 0x3a72d4396918b415549314418834618830c2),(506,p 0x3a72d4316916b4154c8314398834518828c2),(253,p 0x1d396a16b4954c831439882c518828c2),(380,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step19917 : Forces 15 137 13 [1,3,0,11,6,0,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1d314916a4154c8314398834518828c2),(172,p 0x1b2d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step10528 : Forces 15 137 12 [1,3,0,11,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19913⟩, True.intro⟩, True.intro⟩, step19914⟩, step19915⟩, True.intro⟩, True.intro⟩, step19916⟩, step19917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10529 : Forces 15 137 12 [1,3,0,0,6,11,0,10,8,0,0,9,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41524e612729134618830c2),(1111,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step19918 : Forces 15 137 13 [1,3,0,0,6,0,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19919 : Forces 15 137 13 [1,3,12,0,6,0,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19920 : Forces 15 137 13 [1,3,0,12,6,0,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19921 : Forces 15 137 13 [1,3,0,0,6,12,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step19922 : Forces 15 137 13 [1,3,0,0,6,0,11,10,8,12,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19923 : Forces 15 137 13 [1,3,0,0,6,0,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step10530 : Forces 15 137 12 [1,3,0,0,6,0,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19919⟩, step19920⟩, True.intro⟩, step19921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19922⟩, step19923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10531 : Forces 15 137 12 [1,3,0,0,6,0,0,10,8,11,0,9,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10532 : Forces 15 137 12 [1,3,0,0,6,0,0,10,8,0,11,9,5,2] [] Required := by
  refine priced 10001 [(222,p 0x3a729231482a992628f34618830c2),(445,p 0x3a62922d482a992628f2c518828c2),(148,p 0x325a9229482688e628d2c518828c2),(222,p 0x1729492278c628b1c318818c2),(222,p 0x294a2278c628b1c318818c2),(222,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4751 : Forces 15 137 11 [1,3,0,0,6,0,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step10526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10527⟩, step10528⟩, True.intro⟩, step10529⟩, step10530⟩, True.intro⟩, True.intro⟩, step10531⟩, step10532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10533 : Forces 15 137 12 [1,3,0,0,6,0,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa990628f34518828c2),(2,p 0xe96b50b5a4aa688e628d24418820c2),(2,p 0xb5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step10534 : Forces 15 137 12 [1,3,11,0,6,0,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10535 : Forces 15 137 12 [1,3,0,11,6,0,0,0,8,10,0,9,5,2] [] Required := by
  refine priced 10001 [(141,p 0x74e5a872d25d5549314418834618830c2),(704,p 0x74e5a862d25d54c8314398834518828c2),(423,p 0x2d6b2679a318a1c318818c2)] ?_
  decide +kernel

theorem step10536 : Forces 15 137 12 [1,3,0,0,6,11,0,0,8,10,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step19924 : Forces 15 137 13 [1,3,0,0,6,0,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19925 : Forces 15 137 13 [1,3,12,0,6,0,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19926 : Forces 15 137 13 [1,3,0,12,6,0,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step19927 : Forces 15 137 13 [1,3,0,0,6,12,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step19928 : Forces 15 137 13 [1,3,0,0,6,0,11,12,8,10,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19929 : Forces 15 137 13 [1,3,0,0,6,0,11,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10537 : Forces 15 137 12 [1,3,0,0,6,0,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step19924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19925⟩, step19926⟩, True.intro⟩, step19927⟩, True.intro⟩, step19928⟩, True.intro⟩, True.intro⟩, step19929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10538 : Forces 15 137 12 [1,3,0,0,6,0,0,11,8,10,0,9,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10539 : Forces 15 137 12 [1,3,0,0,6,0,0,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step4752 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step10533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10534⟩, step10535⟩, True.intro⟩, step10536⟩, step10537⟩, step10538⟩, True.intro⟩, True.intro⟩, step10539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4753 : Forces 15 137 11 [1,3,0,0,6,0,0,0,8,0,10,9,5,2] [] Required := by
  refine priced 5001 [(294,p 0x74d524baa992628f34518828c2),(131,p 0x64b524aa688e628d2c518828c2),(98,p 0x5ca5249a678e628b1c318818c2),(98,p 0x5ca5249a278c628b1c318818c2),(98,p 0xa5289a268c628b1c318818c2)] ?_
  decide +kernel

theorem step2273 : Forces 15 137 10 [1,3,0,0,6,0,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step4746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4747⟩, step4748⟩, True.intro⟩, step4749⟩, step4750⟩, step4751⟩, True.intro⟩, step4752⟩, step4753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2274 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa990628f34518828c2),(2,p 0x75d2d6a2eaa688e628d24418820c2),(2,p 0x1d2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2275 : Forces 15 137 10 [1,3,9,0,6,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x3ae9cb5195d54c831478c41862083102),(454,p 0x3ae98b51755544731468a41852082902),(1818,p 0x192d6b2689e318c),(455,p 0xc6309a239ce)] ?_
  decide +kernel

theorem step2276 : Forces 15 137 10 [1,3,0,9,6,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3ae9cb5195d54c8314398834518828c2),(434,p 0x74b5acaa689e318a1c318818c2)] ?_
  decide +kernel

theorem step4754 : Forces 15 137 11 [1,3,0,0,6,9,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e610728f34518828c2),(2,p 0x3ae96b51755320e60e728d24418820c2),(2,p 0x74b5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4755 : Forces 15 137 11 [1,3,10,0,6,9,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1d74e5a8caea92730839478c41862083102),(370,p 0x3a5ad65534473982108),(1482,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step4756 : Forces 15 137 11 [1,3,0,10,6,9,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8caea92730839439c834518828c2),(434,p 0x1d2d6b2a9a239cc1c318818c2)] ?_
  decide +kernel

theorem step4757 : Forces 15 137 11 [1,3,0,0,6,9,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(163,p 0x1d74e5a8eae5a0e29061482913c718838c2),(81,p 0x1d74e5a8cae520e29061282913c618830c2),(406,p 0x1d74e5a8cae520e250610828f34518828c2),(732,p 0x7592d6a2a990838b1c318818c2),(81,p 0x7572d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step10540 : Forces 15 137 12 [1,3,0,0,6,9,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10541 : Forces 15 137 12 [1,3,11,0,6,9,0,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10542 : Forces 15 137 12 [1,3,0,11,6,9,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step10543 : Forces 15 137 12 [1,3,0,0,6,9,11,10,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10544 : Forces 15 137 12 [1,3,0,0,6,9,0,10,11,8,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step10545 : Forces 15 137 12 [1,3,0,0,6,9,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step19930 : Forces 15 137 13 [1,3,0,0,6,9,0,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step19931 : Forces 15 137 13 [1,3,12,0,6,9,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19932 : Forces 15 137 13 [1,3,0,12,6,9,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19933 : Forces 15 137 13 [1,3,0,0,6,9,12,10,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(333,p 0x3a72d46cb4a0524e292612929134618830c2),(334,p 0x1d396a2e5250292712930f2c518828c2),(1000,p 0x64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step19934 : Forces 15 137 13 [1,3,0,0,6,9,0,10,12,8,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(666,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step19935 : Forces 15 137 13 [1,3,0,0,6,9,0,10,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10546 : Forces 15 137 12 [1,3,0,0,6,9,0,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step19930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19931⟩, step19932⟩, True.intro⟩, True.intro⟩, step19933⟩, True.intro⟩, step19934⟩, True.intro⟩, step19935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4758 : Forces 15 137 11 [1,3,0,0,6,9,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10541⟩, step10542⟩, True.intro⟩, True.intro⟩, step10543⟩, True.intro⟩, step10544⟩, True.intro⟩, step10545⟩, step10546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4759 : Forces 15 137 11 [1,3,0,0,6,9,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step4760 : Forces 15 137 11 [1,3,0,0,6,9,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 9999 [(62,p 0x1d398b1cc51d5d728e612728f34618830c2),(61,p 0x1d398b1cc51d5d524e612728f34618830c2),(741,p 0x1d398b1cc5195d524e610728f34518828c2),(247,p 0xe98c5954d11ce60e72891c318818c2),(124,p 0xc6309a239ce1c318818c2)] ?_
  decide +kernel

theorem step4761 : Forces 15 137 11 [1,3,0,0,6,9,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step2277 : Forces 15 137 10 [1,3,0,0,6,9,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4755⟩, step4756⟩, True.intro⟩, True.intro⟩, step4757⟩, step4758⟩, step4759⟩, True.intro⟩, step4760⟩, step4761⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
