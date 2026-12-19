import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4826 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4827 : Forces 15 137 11 [1,3,10,0,6,0,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step4828 : Forces 15 137 11 [1,3,0,10,6,0,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(127,p 0xebac9694154c8314418834618830c2),(506,p 0xebac9694154c8314398834518828c2),(253,p 0xebab9494154c831439882c518828c2),(127,p 0xeb2a94941344731439882c518828c2),(126,p 0x1525291e318c)] ?_
  decide +kernel

theorem step10743 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10744 : Forces 15 137 12 [1,3,11,0,6,10,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10745 : Forces 15 137 12 [1,3,0,11,6,10,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d64b4a0a92730939441c834618830c2),(2,p 0x75d64b4a0a92730839439c834518828c2),(1,p 0x75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10746 : Forces 15 137 12 [1,3,0,0,6,10,11,9,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(435,p 0x3aeae5250292712930f2c518828c2),(869,p 0x1d655292812938d24318818c2),(870,p 0xbaa992940b1c318818c2),(435,p 0x5494a42108)] ?_
  decide +kernel

theorem step10747 : Forces 15 137 12 [1,3,0,0,6,10,0,9,11,0,0,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41524e612729134618830c2),(1111,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step20224 : Forces 15 137 13 [1,3,0,0,6,10,0,9,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20225 : Forces 15 137 13 [1,3,12,0,6,10,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20226 : Forces 15 137 13 [1,3,0,12,6,10,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step20227 : Forces 15 137 13 [1,3,0,0,6,10,12,9,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x3a72d474b4a0524e292612929134618830c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(715,p 0x64b5a8a92940b1c318818c2),(238,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step20228 : Forces 15 137 13 [1,3,0,0,6,10,0,9,12,11,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x3a72d4396918b41524e612728f34618830c2),(2,p 0xc5ac88e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2)] ?_
  decide +kernel

theorem step20229 : Forces 15 137 13 [1,3,0,0,6,10,0,9,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10748 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20225⟩, step20226⟩, True.intro⟩, True.intro⟩, step20227⟩, True.intro⟩, step20228⟩, True.intro⟩, step20229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10749 : Forces 15 137 12 [1,3,0,0,6,10,0,9,0,0,11,8,5,2] [] Required := by
  refine priced 10005 [(226,p 0x3ae96941524e612729134618830c2),(75,p 0x3ac96941524e612729134618830c2),(225,p 0x3ac96941524e612728f34618830c2),(76,p 0x3ac96941524e610728f34518828c2),(75,p 0x2ea92941320e60e728d1c318818c2),(902,p 0x175494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4829 : Forces 15 137 11 [1,3,0,0,6,10,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10744⟩, step10745⟩, True.intro⟩, True.intro⟩, step10746⟩, True.intro⟩, step10747⟩, step10748⟩, step10749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4830 : Forces 15 137 11 [1,3,0,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0xebac96940a49c990628f2c518828c2),(416,p 0xebab94940a49c990628f2c518828c2),(834,p 0x6555494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step10750 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step10751 : Forces 15 137 12 [1,3,11,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step20230 : Forces 15 137 13 [1,3,0,11,6,0,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step20231 : Forces 15 137 13 [1,3,12,11,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20232 : Forces 15 137 13 [1,3,0,11,6,12,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(645,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2),(322,p 0xa52839ce)] ?_
  decide +kernel

theorem step20233 : Forces 15 137 13 [1,3,0,11,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step20234 : Forces 15 137 13 [1,3,0,11,6,0,0,9,10,12,0,8,5,2] [] Required := by
  refine priced 10002 [(127,p 0x3a72d4396918b415549314418834618830c2),(506,p 0x3a72d4316916b4154c8314398834518828c2),(253,p 0x1d396a16b4954c831439882c518828c2),(380,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step20235 : Forces 15 137 13 [1,3,0,11,6,0,0,9,10,0,12,8,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1d314916a4154c8314398834518828c2),(172,p 0x1b2d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step10752 : Forces 15 137 12 [1,3,0,11,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20231⟩, True.intro⟩, True.intro⟩, step20232⟩, step20233⟩, True.intro⟩, True.intro⟩, step20234⟩, step20235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10753 : Forces 15 137 12 [1,3,0,0,6,11,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41524e612729134618830c2),(1111,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step20236 : Forces 15 137 13 [1,3,0,0,6,0,11,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step20237 : Forces 15 137 13 [1,3,12,0,6,0,11,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20238 : Forces 15 137 13 [1,3,0,12,6,0,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step20239 : Forces 15 137 13 [1,3,0,0,6,12,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(625,p 0xeba62922d4814a38f2c518828c2),(208,p 0xeb25a92294814a38f2c518828c2),(834,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step20240 : Forces 15 137 13 [1,3,0,0,6,0,11,9,10,12,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20241 : Forces 15 137 13 [1,3,0,0,6,0,11,9,10,0,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step10754 : Forces 15 137 12 [1,3,0,0,6,0,11,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20237⟩, step20238⟩, True.intro⟩, step20239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20240⟩, step20241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10755 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,11,0,8,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10756 : Forces 15 137 12 [1,3,0,0,6,0,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step4831 : Forces 15 137 11 [1,3,0,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10751⟩, step10752⟩, True.intro⟩, step10753⟩, step10754⟩, True.intro⟩, True.intro⟩, step10755⟩, step10756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10757 : Forces 15 137 12 [1,3,0,0,6,0,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10758 : Forces 15 137 12 [1,3,11,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10759 : Forces 15 137 12 [1,3,0,11,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c9694154c8314398834518828c2),(1,p 0x74e5a8b9494154c8314398834518828c2)] ?_
  decide +kernel

theorem step20242 : Forces 15 137 13 [1,3,0,0,6,11,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20243 : Forces 15 137 13 [1,3,12,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20244 : Forces 15 137 13 [1,3,0,12,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step36067 : Forces 15 137 15 [1,3,0,0,6,11,12,9,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36068 : Forces 15 137 15 [1,3,14,0,6,11,12,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step36069 : Forces 15 137 15 [1,3,0,14,6,11,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step36070 : Forces 15 137 15 [1,3,0,0,6,11,12,9,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step36071 : Forces 15 137 15 [1,3,0,0,6,11,12,9,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step30237 : Forces 15 137 14 [1,3,0,0,6,11,12,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36068⟩, step36069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36070⟩, True.intro⟩, step36071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20245 : Forces 15 137 13 [1,3,0,0,6,11,12,9,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step30237
  decide +kernel

theorem step20246 : Forces 15 137 13 [1,3,0,0,6,11,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20247 : Forces 15 137 13 [1,3,0,0,6,11,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10760 : Forces 15 137 12 [1,3,0,0,6,11,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20243⟩, step20244⟩, True.intro⟩, True.intro⟩, step20245⟩, True.intro⟩, step20246⟩, True.intro⟩, step20247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20248 : Forces 15 137 13 [1,3,0,0,6,0,11,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20249 : Forces 15 137 13 [1,3,12,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20250 : Forces 15 137 13 [1,3,0,12,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step36072 : Forces 15 137 15 [1,3,0,0,6,12,11,9,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36073 : Forces 15 137 15 [1,3,14,0,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step36074 : Forces 15 137 15 [1,3,0,14,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step36075 : Forces 15 137 15 [1,3,0,0,6,12,11,9,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step36076 : Forces 15 137 15 [1,3,0,0,6,12,11,9,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step30238 : Forces 15 137 14 [1,3,0,0,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36073⟩, step36074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36075⟩, True.intro⟩, step36076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20251 : Forces 15 137 13 [1,3,0,0,6,12,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step30238
  decide +kernel

theorem step20252 : Forces 15 137 13 [1,3,0,0,6,0,11,9,12,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20253 : Forces 15 137 13 [1,3,0,0,6,0,11,9,0,10,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step10761 : Forces 15 137 12 [1,3,0,0,6,0,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20249⟩, step20250⟩, True.intro⟩, step20251⟩, True.intro⟩, True.intro⟩, step20252⟩, True.intro⟩, step20253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10762 : Forces 15 137 12 [1,3,0,0,6,0,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 10000 [(141,p 0x74e5a872d239682ea94629134618830c2),(141,p 0x74e5a872d231682aa92629134618830c2),(47,p 0x74e5a86ad22d682a990628f2c518828c2),(328,p 0x74e5a862d22d682a990628f2c518828c2),(47,p 0x74e5a862d22d682a990628d2c518828c2),(939,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10763 : Forces 15 137 12 [1,3,0,0,6,0,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4832 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step10757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10758⟩, step10759⟩, True.intro⟩, step10760⟩, step10761⟩, True.intro⟩, step10762⟩, True.intro⟩, step10763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4833 : Forces 15 137 11 [1,3,0,0,6,0,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 9998 [(156,p 0x7592d282a992628f34518828c2),(469,p 0x7592d282a990628f34518828c2),(156,p 0x7592d282a990628f2c518828c2),(313,p 0x5d525282278c628b1c318818c2),(156,p 0x55325282278c628b1c318818c2),(312,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2297 : Forces 15 137 10 [1,3,0,0,6,0,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step4826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4827⟩, step4828⟩, True.intro⟩, step4829⟩, step4830⟩, True.intro⟩, step4831⟩, step4832⟩, step4833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4834 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step4835 : Forces 15 137 11 [1,3,10,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step4836 : Forces 15 137 11 [1,3,0,10,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0xeba62925d54c8314398834518828c2),(527,p 0xeb25a9255344731439882c518828c2),(526,p 0x5ca52889e318c),(526,p 0xa52889e318c)] ?_
  decide +kernel

theorem step4837 : Forces 15 137 11 [1,3,0,0,6,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0xeba72925d528e612729134618830c2),(196,p 0xeba72925d524e612728f34618830c2),(392,p 0xdaa52924d11ce60e728b1c318818c2),(589,p 0x65529492678e730b1c318818c2)] ?_
  decide +kernel

theorem step4838 : Forces 15 137 11 [1,3,0,0,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xeba629254a41c990628f2c518828c2),(834,p 0xcaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10764 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step10765 : Forces 15 137 12 [1,3,11,0,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step20254 : Forces 15 137 13 [1,3,0,11,6,0,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step20255 : Forces 15 137 13 [1,3,12,11,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20256 : Forces 15 137 13 [1,3,0,11,6,12,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(645,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2),(322,p 0xa52839ce)] ?_
  decide +kernel

theorem step20257 : Forces 15 137 13 [1,3,0,11,6,0,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step20258 : Forces 15 137 13 [1,3,0,11,6,0,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(127,p 0x3a72d4396918b415549314418834618830c2),(506,p 0x3a72d4316916b4154c8314398834518828c2),(253,p 0x1d396a16b4954c831439882c518828c2),(380,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step20259 : Forces 15 137 13 [1,3,0,11,6,0,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1d314916a4154c8314398834518828c2),(172,p 0x1b2d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step10766 : Forces 15 137 12 [1,3,0,11,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20255⟩, True.intro⟩, True.intro⟩, step20256⟩, step20257⟩, True.intro⟩, True.intro⟩, step20258⟩, step20259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10767 : Forces 15 137 12 [1,3,0,0,6,11,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41524e612729134618830c2),(1111,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step20260 : Forces 15 137 13 [1,3,0,0,6,0,11,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step20261 : Forces 15 137 13 [1,3,12,0,6,0,11,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20262 : Forces 15 137 13 [1,3,0,12,6,0,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step20263 : Forces 15 137 13 [1,3,0,0,6,12,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(625,p 0xeba62922d4814a38f2c518828c2),(208,p 0xeb25a92294814a38f2c518828c2),(834,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step20264 : Forces 15 137 13 [1,3,0,0,6,0,11,10,9,12,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step20265 : Forces 15 137 13 [1,3,0,0,6,0,11,10,9,0,12,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d314916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step10768 : Forces 15 137 12 [1,3,0,0,6,0,11,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20261⟩, step20262⟩, True.intro⟩, step20263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20264⟩, step20265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10769 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,11,0,8,5,2] [] Required := by
  refine priced 10000 [(141,p 0x74e5a872d239682ea94629134618830c2),(141,p 0x74e5a872d231682aa92629134618830c2),(47,p 0x74e5a86ad22d682a990628f2c518828c2),(328,p 0x74e5a862d22d682a990628f2c518828c2),(47,p 0x74e5a862d22d682a990628d2c518828c2),(939,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10770 : Forces 15 137 12 [1,3,0,0,6,0,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step4839 : Forces 15 137 11 [1,3,0,0,6,0,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10765⟩, step10766⟩, True.intro⟩, step10767⟩, step10768⟩, True.intro⟩, True.intro⟩, step10769⟩, step10770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10771 : Forces 15 137 12 [1,3,0,0,6,0,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa990628f34518828c2),(2,p 0xe96b50b5a4aa688e628d24418820c2),(2,p 0xb5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step10772 : Forces 15 137 12 [1,3,11,0,6,0,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10773 : Forces 15 137 12 [1,3,0,11,6,0,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 10001 [(141,p 0x74e5a872d25d5549314418834618830c2),(704,p 0x74e5a862d25d54c8314398834518828c2),(423,p 0x2d6b2679a318a1c318818c2)] ?_
  decide +kernel

theorem step10774 : Forces 15 137 12 [1,3,0,0,6,11,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step20266 : Forces 15 137 13 [1,3,0,0,6,0,11,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20267 : Forces 15 137 13 [1,3,12,0,6,0,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step20268 : Forces 15 137 13 [1,3,0,12,6,0,11,0,9,10,0,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step20269 : Forces 15 137 13 [1,3,0,0,6,12,11,0,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step20270 : Forces 15 137 13 [1,3,0,0,6,0,11,12,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20271 : Forces 15 137 13 [1,3,0,0,6,0,11,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10775 : Forces 15 137 12 [1,3,0,0,6,0,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20267⟩, step20268⟩, True.intro⟩, step20269⟩, True.intro⟩, step20270⟩, True.intro⟩, True.intro⟩, step20271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10776 : Forces 15 137 12 [1,3,0,0,6,0,0,11,9,10,0,8,5,2] [] Required := by
  refine priced 10000 [(141,p 0x74e5a872d239682ea94629134618830c2),(141,p 0x74e5a872d231682aa92629134618830c2),(47,p 0x74e5a86ad22d682a990628f2c518828c2),(328,p 0x74e5a862d22d682a990628f2c518828c2),(47,p 0x74e5a862d22d682a990628d2c518828c2),(939,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10777 : Forces 15 137 12 [1,3,0,0,6,0,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step4840 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step10771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10772⟩, step10773⟩, True.intro⟩, step10774⟩, step10775⟩, step10776⟩, True.intro⟩, True.intro⟩, step10777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4841 : Forces 15 137 11 [1,3,0,0,6,0,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 5001 [(294,p 0x74d524baa992628f34518828c2),(131,p 0x64b524aa688e628d2c518828c2),(98,p 0x5ca5249a678e628b1c318818c2),(98,p 0x5ca5249a278c628b1c318818c2),(98,p 0xa5289a268c628b1c318818c2)] ?_
  decide +kernel

theorem step2298 : Forces 15 137 10 [1,3,0,0,6,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step4834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4835⟩, step4836⟩, True.intro⟩, step4837⟩, step4838⟩, step4839⟩, True.intro⟩, step4840⟩, step4841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
