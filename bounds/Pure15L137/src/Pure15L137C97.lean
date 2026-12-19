import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4858 : Forces 15 137 11 [1,3,0,8,0,6,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e622394834518828c2),(2,p 0x3aeaeb94941320e61e314824418820c2),(2,p 0xeaeaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step4859 : Forces 15 137 11 [1,3,10,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abaea9294111ce61a2948)] ?_
  decide +kernel

theorem step4860 : Forces 15 137 11 [1,3,0,8,10,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d64b4a0a92730939441c834618830c2),(2,p 0x1d75d64b4a0a92730839439c834518828c2),(1,p 0x1d75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step4861 : Forces 15 137 11 [1,3,0,8,0,6,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step10813 : Forces 15 137 12 [1,3,0,8,0,6,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step10814 : Forces 15 137 12 [1,3,11,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step10815 : Forces 15 137 12 [1,3,0,8,11,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step10816 : Forces 15 137 12 [1,3,0,8,0,6,11,9,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step20320 : Forces 15 137 13 [1,3,0,8,0,6,0,9,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20321 : Forces 15 137 13 [1,3,12,8,0,6,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step20322 : Forces 15 137 13 [1,3,0,8,12,6,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x75d396a18b48b5a0a94730939441c834618830c2),(2,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20323 : Forces 15 137 13 [1,3,0,8,0,6,12,9,10,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20324 : Forces 15 137 13 [1,3,0,8,0,6,0,9,10,11,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20325 : Forces 15 137 13 [1,3,0,8,0,6,0,9,10,11,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10817 : Forces 15 137 12 [1,3,0,8,0,6,0,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20321⟩, True.intro⟩, step20322⟩, True.intro⟩, step20323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20324⟩, step20325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10818 : Forces 15 137 12 [1,3,0,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step10819 : Forces 15 137 12 [1,3,0,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine priced 10004 [(303,p 0x75d394918a41528e626414834618830c2),(152,p 0x75d394916a41528e626414834618830c2),(151,p 0x757294914a41324e61e314824418820c2),(606,p 0x757294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step4862 : Forces 15 137 11 [1,3,0,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10814⟩, True.intro⟩, step10815⟩, True.intro⟩, step10816⟩, True.intro⟩, True.intro⟩, step10817⟩, step10818⟩, step10819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10820 : Forces 15 137 12 [1,3,0,8,0,6,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10821 : Forces 15 137 12 [1,3,11,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1d64b5a8a92941120e61a3148)] ?_
  decide +kernel

theorem step10822 : Forces 15 137 12 [1,3,0,8,11,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10823 : Forces 15 137 12 [1,3,0,8,0,6,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xeba72d464b4a0524e292622414834618830c2),(583,p 0xeba62d45ca4a04a4e25261e314824418820c2),(83,p 0xeba62d454a4a04a4e25261e314824418820c2),(84,p 0x75d316a2a525025271e314824418820c2),(83,p 0x75b2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step20326 : Forces 15 137 13 [1,3,0,8,0,6,0,9,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20327 : Forces 15 137 13 [1,3,12,8,0,6,0,9,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step20328 : Forces 15 137 13 [1,3,0,8,12,6,0,9,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step20329 : Forces 15 137 13 [1,3,0,8,0,6,12,9,11,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20330 : Forces 15 137 13 [1,3,0,8,0,6,0,9,11,10,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step30256 : Forces 15 137 14 [1,3,0,8,0,6,0,9,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30257 : Forces 15 137 14 [1,3,13,8,0,6,0,9,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30258 : Forces 15 137 14 [1,3,0,8,13,6,0,9,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30259 : Forces 15 137 14 [1,3,0,8,0,6,13,9,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step30260 : Forces 15 137 14 [1,3,0,8,0,6,0,9,11,10,13,12,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step20331 : Forces 15 137 13 [1,3,0,8,0,6,0,9,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step30256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30257⟩, True.intro⟩, step30258⟩, True.intro⟩, step30259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10824 : Forces 15 137 12 [1,3,0,8,0,6,0,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20327⟩, True.intro⟩, step20328⟩, True.intro⟩, step20329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20330⟩, step20331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10825 : Forces 15 137 12 [1,3,0,8,0,6,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step20332 : Forces 15 137 13 [1,3,0,8,0,6,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20333 : Forces 15 137 13 [1,3,12,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20334 : Forces 15 137 13 [1,3,0,8,12,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20335 : Forces 15 137 13 [1,3,0,8,0,6,12,9,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30261 : Forces 15 137 14 [1,3,0,8,0,6,0,9,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30262 : Forces 15 137 14 [1,3,13,8,0,6,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30263 : Forces 15 137 14 [1,3,0,8,13,6,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step30264 : Forces 15 137 14 [1,3,0,8,0,6,13,9,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step30265 : Forces 15 137 14 [1,3,0,8,0,6,0,9,12,10,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step20336 : Forces 15 137 13 [1,3,0,8,0,6,0,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step30261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30262⟩, True.intro⟩, step30263⟩, True.intro⟩, step30264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20337 : Forces 15 137 13 [1,3,0,8,0,6,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(661,p 0xc96941524e622394834518828c2),(23,p 0xb94941524e61e39482c418820c2),(392,p 0xb94941320e61e314824418820c2),(23,p 0xa94941320e61e314824418820c2),(44,p 0xa94941320e61a314824418820c2),(57,p 0xa94941120e61a314824418820c2),(22,p 0xa9294111ce616294824418820c2),(22,p 0xa9294111ce6162948),(45,p 0x29291e39cc),(23,p 0xa4a439ce)] ?_
  decide +kernel

theorem step10826 : Forces 15 137 12 [1,3,0,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20333⟩, True.intro⟩, step20334⟩, True.intro⟩, step20335⟩, True.intro⟩, step20336⟩, True.intro⟩, step20337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4863 : Forces 15 137 11 [1,3,0,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10821⟩, True.intro⟩, step10822⟩, True.intro⟩, step10823⟩, True.intro⟩, step10824⟩, True.intro⟩, step10825⟩, step10826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4864 : Forces 15 137 11 [1,3,0,8,0,6,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step10827 : Forces 15 137 12 [1,3,0,8,0,6,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10828 : Forces 15 137 12 [1,3,11,8,0,6,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10829 : Forces 15 137 12 [1,3,0,8,11,6,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step10830 : Forces 15 137 12 [1,3,0,8,0,6,11,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step10831 : Forces 15 137 12 [1,3,0,8,0,6,0,9,11,0,0,10,5,2] [] Required := by
  refine priced 10003 [(417,p 0x75d394918a41528e626414834618830c2),(416,p 0x757294914a41320e61e314824418820c2),(417,p 0x757294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step20338 : Forces 15 137 13 [1,3,0,8,0,6,0,9,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20339 : Forces 15 137 13 [1,3,12,8,0,6,0,9,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20340 : Forces 15 137 13 [1,3,0,8,12,6,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20341 : Forces 15 137 13 [1,3,0,8,0,6,12,9,0,11,0,10,5,2] [] Required := by
  refine priced 10003 [(208,p 0x3a72d474b4a0524e292622414834618830c2),(209,p 0x3a72d464b4a0524e292622414834618830c2),(833,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30266 : Forces 15 137 14 [1,3,0,8,0,6,0,9,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30267 : Forces 15 137 14 [1,3,13,8,0,6,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30268 : Forces 15 137 14 [1,3,0,8,13,6,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step30269 : Forces 15 137 14 [1,3,0,8,0,6,13,9,12,11,0,10,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(167,p 0x3a62d42d691e314824418820c2),(833,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30270 : Forces 15 137 14 [1,3,0,8,0,6,0,9,12,11,13,10,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step20342 : Forces 15 137 13 [1,3,0,8,0,6,0,9,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step30266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30267⟩, True.intro⟩, step30268⟩, True.intro⟩, step30269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20343 : Forces 15 137 13 [1,3,0,8,0,6,0,9,0,11,12,10,5,2] [] Required := by
  refine priced 10001 [(611,p 0xc96941524e622394834518828c2),(534,p 0xb94941320e61e314824418820c2),(76,p 0x2e4a504c7398394a1c318818c2),(77,p 0x264a50447398314a1c318818c2),(76,p 0x992940739c314a1c318818c2)] ?_
  decide +kernel

theorem step10832 : Forces 15 137 12 [1,3,0,8,0,6,0,9,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step20338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20339⟩, True.intro⟩, step20340⟩, True.intro⟩, step20341⟩, True.intro⟩, step20342⟩, True.intro⟩, step20343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10833 : Forces 15 137 12 [1,3,0,8,0,6,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 9997 [(376,p 0x3ae98941528e626414834618830c2),(54,p 0x3ab94941324e61e314824418820c2),(269,p 0x32b94941320e61e314824418820c2),(215,p 0x32a94941320e61e314824418820c2),(108,p 0x32a92941320e61e314824418820c2),(53,p 0x2ea92941320e61e314824418820c2),(215,p 0x2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step4865 : Forces 15 137 11 [1,3,0,8,0,6,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step10827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10828⟩, True.intro⟩, step10829⟩, True.intro⟩, step10830⟩, True.intro⟩, step10831⟩, step10832⟩, step10833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2305 : Forces 15 137 10 [1,3,0,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4859⟩, True.intro⟩, step4860⟩, True.intro⟩, step4861⟩, True.intro⟩, step4862⟩, step4863⟩, step4864⟩, step4865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4866 : Forces 15 137 11 [1,3,0,8,0,6,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e622394834518828c2),(2,p 0x3aeae5a9255320e61e314824418820c2),(2,p 0xeaea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step4867 : Forces 15 137 11 [1,3,10,8,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3aeae5a9255320e61e3148),(1667,p 0x3abae52924cf1ce61a2948),(833,p 0xb94a5113c7398294a)] ?_
  decide +kernel

theorem step4868 : Forces 15 137 11 [1,3,0,8,10,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x1d75d31492ea92730939441c834618830c2),(577,p 0x1d75d31492ea92730839439c834518828c2),(193,p 0x1d75b2d492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step10834 : Forces 15 137 12 [1,3,0,8,0,6,10,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10835 : Forces 15 137 12 [1,3,11,8,0,6,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d7572d492a4a0e21061e3148),(1,p 0xeaeb94a49321071a3148)] ?_
  decide +kernel

theorem step10836 : Forces 15 137 12 [1,3,0,8,11,6,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xebae9ca49729071483094144a083c718838c2),(1,p 0x75d74c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step10837 : Forces 15 137 12 [1,3,0,8,0,6,10,11,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step20344 : Forces 15 137 13 [1,3,0,8,0,6,10,0,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20345 : Forces 15 137 13 [1,3,12,8,0,6,10,0,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step20346 : Forces 15 137 13 [1,3,0,8,12,6,10,0,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step20347 : Forces 15 137 13 [1,3,0,8,0,6,10,12,9,11,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xeba62d42d691e39482c418820c2),(1,p 0xeba5ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step20348 : Forces 15 137 13 [1,3,0,8,0,6,10,0,9,11,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30271 : Forces 15 137 14 [1,3,0,8,0,6,10,0,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30272 : Forces 15 137 14 [1,3,13,8,0,6,10,0,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30273 : Forces 15 137 14 [1,3,0,8,13,6,10,0,9,11,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30274 : Forces 15 137 14 [1,3,0,8,0,6,10,13,9,11,0,12,5,2] [] Required := by
  refine priced 9999 [(333,p 0x74e5a872d22d6826414834618830c2),(934,p 0x3a5ad42d691e314824418820c2),(66,p 0x2d6b1e314824418820c2)] ?_
  decide +kernel

theorem step30275 : Forces 15 137 14 [1,3,0,8,0,6,10,0,9,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20349 : Forces 15 137 13 [1,3,0,8,0,6,10,0,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step30271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30272⟩, True.intro⟩, step30273⟩, True.intro⟩, True.intro⟩, step30274⟩, True.intro⟩, True.intro⟩, step30275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10838 : Forces 15 137 12 [1,3,0,8,0,6,10,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20345⟩, True.intro⟩, step20346⟩, True.intro⟩, True.intro⟩, step20347⟩, True.intro⟩, True.intro⟩, step20348⟩, step20349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10839 : Forces 15 137 12 [1,3,0,8,0,6,10,0,9,0,11,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10840 : Forces 15 137 12 [1,3,0,8,0,6,10,0,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step4869 : Forces 15 137 11 [1,3,0,8,0,6,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10835⟩, True.intro⟩, step10836⟩, True.intro⟩, True.intro⟩, step10837⟩, True.intro⟩, step10838⟩, step10839⟩, step10840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10841 : Forces 15 137 12 [1,3,0,8,0,6,0,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step10842 : Forces 15 137 12 [1,3,11,8,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step10843 : Forces 15 137 12 [1,3,0,8,11,6,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step10844 : Forces 15 137 12 [1,3,0,8,0,6,11,10,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step20350 : Forces 15 137 13 [1,3,0,8,0,6,0,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20351 : Forces 15 137 13 [1,3,12,8,0,6,0,10,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step20352 : Forces 15 137 13 [1,3,0,8,12,6,0,10,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step20353 : Forces 15 137 13 [1,3,0,8,0,6,12,10,9,11,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(1000,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step20354 : Forces 15 137 13 [1,3,0,8,0,6,0,10,9,11,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20355 : Forces 15 137 13 [1,3,0,8,0,6,0,10,9,11,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10845 : Forces 15 137 12 [1,3,0,8,0,6,0,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20351⟩, True.intro⟩, step20352⟩, True.intro⟩, step20353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20354⟩, step20355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10846 : Forces 15 137 12 [1,3,0,8,0,6,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step10847 : Forces 15 137 12 [1,3,0,8,0,6,0,10,9,0,0,11,5,2] [] Required := by
  refine priced 10004 [(152,p 0x75d394918a41528e626414834618830c2),(303,p 0x75d394916a41528e626414834618830c2),(151,p 0x7572d4914a41324e61e314824418820c2),(606,p 0x757294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step4870 : Forces 15 137 11 [1,3,0,8,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10842⟩, True.intro⟩, step10843⟩, True.intro⟩, step10844⟩, True.intro⟩, True.intro⟩, step10845⟩, step10846⟩, step10847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10848 : Forces 15 137 12 [1,3,0,8,0,6,0,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step10849 : Forces 15 137 12 [1,3,11,8,0,6,0,0,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step10850 : Forces 15 137 12 [1,3,0,8,11,6,0,0,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step20356 : Forces 15 137 13 [1,3,0,8,0,6,11,0,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20357 : Forces 15 137 13 [1,3,12,8,0,6,11,0,9,10,0,0,5,2] [] Required := by
  refine priced 4998 [(128,p 0x75d396a1cb49729071483111ca40e51872883942),(513,p 0xeba5ad42d692a4a0e21061e3148),(128,p 0x7572d6a26420e21061a2948)] ?_
  decide +kernel

theorem step20358 : Forces 15 137 13 [1,3,0,8,12,6,11,0,9,10,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a18b497290714830941442083c718838c2),(615,p 0x3ae9cb50c5a4b948389418420a34518828c2),(154,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step20359 : Forces 15 137 13 [1,3,0,8,0,6,11,12,9,10,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(1000,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step20360 : Forces 15 137 13 [1,3,0,8,0,6,11,0,9,10,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20361 : Forces 15 137 13 [1,3,0,8,0,6,11,0,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10851 : Forces 15 137 12 [1,3,0,8,0,6,11,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20357⟩, True.intro⟩, step20358⟩, True.intro⟩, True.intro⟩, step20359⟩, True.intro⟩, True.intro⟩, step20360⟩, step20361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20362 : Forces 15 137 13 [1,3,0,8,0,6,0,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step20363 : Forces 15 137 13 [1,3,12,8,0,6,0,11,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step20364 : Forces 15 137 13 [1,3,0,8,12,6,0,11,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step20365 : Forces 15 137 13 [1,3,0,8,0,6,12,11,9,10,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(1000,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step20366 : Forces 15 137 13 [1,3,0,8,0,6,0,11,9,10,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step20367 : Forces 15 137 13 [1,3,0,8,0,6,0,11,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10852 : Forces 15 137 12 [1,3,0,8,0,6,0,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20363⟩, True.intro⟩, step20364⟩, True.intro⟩, step20365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20366⟩, step20367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10853 : Forces 15 137 12 [1,3,0,8,0,6,0,0,9,10,11,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xe9cc58e62873125d528e622394834618830c2),(555,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step20368 : Forces 15 137 13 [1,3,0,8,0,6,0,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step20369 : Forces 15 137 13 [1,3,12,8,0,6,0,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20370 : Forces 15 137 13 [1,3,0,8,12,6,0,0,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20371 : Forces 15 137 13 [1,3,0,8,0,6,12,0,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30276 : Forces 15 137 14 [1,3,0,8,0,6,0,12,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30277 : Forces 15 137 14 [1,3,13,8,0,6,0,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30278 : Forces 15 137 14 [1,3,0,8,13,6,0,12,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30279 : Forces 15 137 14 [1,3,0,8,0,6,13,12,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30280 : Forces 15 137 14 [1,3,0,8,0,6,0,12,9,10,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step20372 : Forces 15 137 13 [1,3,0,8,0,6,0,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step30276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30277⟩, True.intro⟩, step30278⟩, True.intro⟩, step30279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20373 : Forces 15 137 13 [1,3,0,8,0,6,0,0,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10854 : Forces 15 137 12 [1,3,0,8,0,6,0,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20369⟩, True.intro⟩, step20370⟩, True.intro⟩, step20371⟩, step20372⟩, True.intro⟩, True.intro⟩, step20373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4871 : Forces 15 137 11 [1,3,0,8,0,6,0,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10849⟩, True.intro⟩, step10850⟩, True.intro⟩, step10851⟩, step10852⟩, True.intro⟩, True.intro⟩, step10853⟩, step10854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4872 : Forces 15 137 11 [1,3,0,8,0,6,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d524e622394834518828c2),(1,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step10855 : Forces 15 137 12 [1,3,0,8,0,6,0,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step10856 : Forces 15 137 12 [1,3,11,8,0,6,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10857 : Forces 15 137 12 [1,3,0,8,11,6,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step10858 : Forces 15 137 12 [1,3,0,8,0,6,11,0,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step20374 : Forces 15 137 13 [1,3,0,8,0,6,0,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step20375 : Forces 15 137 13 [1,3,12,8,0,6,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20376 : Forces 15 137 13 [1,3,0,8,12,6,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step20377 : Forces 15 137 13 [1,3,0,8,0,6,12,11,9,0,0,10,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step30281 : Forces 15 137 14 [1,3,0,8,0,6,0,11,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30282 : Forces 15 137 14 [1,3,13,8,0,6,0,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30283 : Forces 15 137 14 [1,3,0,8,13,6,0,11,9,12,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step30284 : Forces 15 137 14 [1,3,0,8,0,6,13,11,9,12,0,10,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(167,p 0x3a62d42d691e314824418820c2),(833,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30285 : Forces 15 137 14 [1,3,0,8,0,6,0,11,9,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step20378 : Forces 15 137 13 [1,3,0,8,0,6,0,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step30281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30282⟩, True.intro⟩, step30283⟩, True.intro⟩, step30284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20379 : Forces 15 137 13 [1,3,0,8,0,6,0,11,9,0,12,10,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step10859 : Forces 15 137 12 [1,3,0,8,0,6,0,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step20374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20375⟩, True.intro⟩, step20376⟩, True.intro⟩, step20377⟩, True.intro⟩, True.intro⟩, step20378⟩, step20379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20380 : Forces 15 137 13 [1,3,0,8,0,6,0,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step20381 : Forces 15 137 13 [1,3,12,8,0,6,0,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20382 : Forces 15 137 13 [1,3,0,8,12,6,0,0,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step30286 : Forces 15 137 14 [1,3,0,8,0,6,12,0,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30287 : Forces 15 137 14 [1,3,13,8,0,6,12,0,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30288 : Forces 15 137 14 [1,3,0,8,13,6,12,0,9,11,0,10,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step36091 : Forces 15 137 15 [1,3,0,8,0,6,12,13,9,11,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36092 : Forces 15 137 15 [1,3,14,8,0,6,12,13,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36093 : Forces 15 137 15 [1,3,0,8,14,6,12,13,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36094 : Forces 15 137 15 [1,3,0,8,0,6,12,13,9,11,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step30289 : Forces 15 137 14 [1,3,0,8,0,6,12,13,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step36091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36092⟩, True.intro⟩, step36093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30290 : Forces 15 137 14 [1,3,0,8,0,6,12,0,9,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20383 : Forces 15 137 13 [1,3,0,8,0,6,12,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step30286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30287⟩, True.intro⟩, step30288⟩, True.intro⟩, True.intro⟩, step30289⟩, True.intro⟩, True.intro⟩, step30290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30291 : Forces 15 137 14 [1,3,0,8,0,6,0,12,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30292 : Forces 15 137 14 [1,3,13,8,0,6,0,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30293 : Forces 15 137 14 [1,3,0,8,13,6,0,12,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step36095 : Forces 15 137 15 [1,3,0,8,0,6,13,12,9,11,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36096 : Forces 15 137 15 [1,3,14,8,0,6,13,12,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36097 : Forces 15 137 15 [1,3,0,8,14,6,13,12,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36098 : Forces 15 137 15 [1,3,0,8,0,6,13,12,9,11,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step30294 : Forces 15 137 14 [1,3,0,8,0,6,13,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step36095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36096⟩, True.intro⟩, step36097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30295 : Forces 15 137 14 [1,3,0,8,0,6,0,12,9,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step20384 : Forces 15 137 13 [1,3,0,8,0,6,0,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step30291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30292⟩, True.intro⟩, step30293⟩, True.intro⟩, step30294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20385 : Forces 15 137 13 [1,3,0,8,0,6,0,0,9,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10860 : Forces 15 137 12 [1,3,0,8,0,6,0,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step20380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20381⟩, True.intro⟩, step20382⟩, True.intro⟩, step20383⟩, step20384⟩, True.intro⟩, True.intro⟩, step20385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10861 : Forces 15 137 12 [1,3,0,8,0,6,0,0,9,0,11,10,5,2] [] Required := by
  refine priced 9998 [(93,p 0x3a729265528e626414834618830c2),(277,p 0x3a72925d524e622414834618830c2),(93,p 0x3a629255324e61e394824418820c2),(833,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step4873 : Forces 15 137 11 [1,3,0,8,0,6,0,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step10855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10856⟩, True.intro⟩, step10857⟩, True.intro⟩, step10858⟩, step10859⟩, True.intro⟩, step10860⟩, step10861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2306 : Forces 15 137 10 [1,3,0,8,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4867⟩, True.intro⟩, step4868⟩, True.intro⟩, step4869⟩, step4870⟩, True.intro⟩, step4871⟩, step4872⟩, step4873⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
