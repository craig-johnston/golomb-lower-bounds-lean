import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4482 : Forces 15 137 11 [1,3,0,6,0,0,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a9a2394834518828c2),(2,p 0x1d5d729282689e314824418820c2),(2,p 0x5d55494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4483 : Forces 15 137 11 [1,3,10,6,0,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 2 4 11 14 16 ?_
  decide +kernel

theorem step4484 : Forces 15 137 11 [1,3,0,6,10,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 11 14 16 ?_
  decide +kernel

theorem step9791 : Forces 15 137 12 [1,3,0,6,0,10,0,8,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9792 : Forces 15 137 12 [1,3,11,6,0,10,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9793 : Forces 15 137 12 [1,3,0,6,11,10,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d64b4a0a92730939441c834618830c2),(2,p 0x75d64b4a0a92730839439c834518828c2),(1,p 0x75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step9794 : Forces 15 137 12 [1,3,0,6,0,10,11,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x75d64b4a0524e29262241482c518828c2),(953,p 0x3abaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step18748 : Forces 15 137 13 [1,3,0,6,0,10,0,8,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18749 : Forces 15 137 13 [1,3,12,6,0,10,0,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18750 : Forces 15 137 13 [1,3,0,6,12,10,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 99 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(2,p 0x3ae98a48b520a92730939441c834618830c2),(1,p 0x1d64a52452904c839839ca2c518828c2),(2,p 0x1d5ca52452904c839839ca24418820c2),(1,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step18751 : Forces 15 137 13 [1,3,0,6,0,10,12,8,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x1d74c5245a9029472239482c518828c2),(953,p 0xeae529229481e314824418820c2),(476,p 0xa528294a)] ?_
  decide +kernel

theorem step29237 : Forces 15 137 14 [1,3,0,6,0,10,0,8,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29238 : Forces 15 137 14 [1,3,13,6,0,10,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29239 : Forces 15 137 14 [1,3,0,6,13,10,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step29240 : Forces 15 137 14 [1,3,0,6,0,10,13,8,11,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step29241 : Forces 15 137 14 [1,3,0,6,0,10,0,8,11,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18752 : Forces 15 137 13 [1,3,0,6,0,10,0,8,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29238⟩, True.intro⟩, step29239⟩, True.intro⟩, step29240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18753 : Forces 15 137 13 [1,3,0,6,0,10,0,8,11,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9795 : Forces 15 137 12 [1,3,0,6,0,10,0,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18749⟩, True.intro⟩, step18750⟩, True.intro⟩, step18751⟩, True.intro⟩, True.intro⟩, step18752⟩, step18753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18754 : Forces 15 137 13 [1,3,0,6,0,10,0,8,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18755 : Forces 15 137 13 [1,3,12,6,0,10,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18756 : Forces 15 137 13 [1,3,0,6,12,10,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step18757 : Forces 15 137 13 [1,3,0,6,0,10,12,8,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c518828c2),(666,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step29242 : Forces 15 137 14 [1,3,0,6,0,10,0,8,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29243 : Forces 15 137 14 [1,3,13,6,0,10,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29244 : Forces 15 137 14 [1,3,0,6,13,10,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step29245 : Forces 15 137 14 [1,3,0,6,0,10,13,8,12,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step29246 : Forces 15 137 14 [1,3,0,6,0,10,0,8,12,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18758 : Forces 15 137 13 [1,3,0,6,0,10,0,8,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29243⟩, True.intro⟩, step29244⟩, True.intro⟩, step29245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18759 : Forces 15 137 13 [1,3,0,6,0,10,0,8,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9796 : Forces 15 137 12 [1,3,0,6,0,10,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18755⟩, True.intro⟩, step18756⟩, True.intro⟩, step18757⟩, True.intro⟩, step18758⟩, True.intro⟩, step18759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9797 : Forces 15 137 12 [1,3,0,6,0,10,0,8,0,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step4485 : Forces 15 137 11 [1,3,0,6,0,10,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9792⟩, True.intro⟩, step9793⟩, True.intro⟩, step9794⟩, True.intro⟩, step9795⟩, step9796⟩, step9797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4486 : Forces 15 137 11 [1,3,0,6,0,0,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(208,p 0xebac96940a49c9a239482c518828c2),(625,p 0xebab94940a49c9a239482c518828c2),(417,p 0xeaea94940949c89a314824418820c2),(417,p 0x5494a4318c)] ?_
  decide +kernel

theorem step9798 : Forces 15 137 12 [1,3,0,6,0,0,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step9799 : Forces 15 137 12 [1,3,11,6,0,0,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step18760 : Forces 15 137 13 [1,3,0,6,11,0,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step18761 : Forces 15 137 13 [1,3,12,6,11,0,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18762 : Forces 15 137 13 [1,3,0,6,11,12,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 99 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(2,p 0x3ae98a48b520a92730939441c834618830c2),(1,p 0x1d64a52452904c839839ca2c518828c2),(2,p 0x1d5ca52452904c839839ca24418820c2),(1,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step18763 : Forces 15 137 13 [1,3,0,6,11,0,12,8,10,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29247 : Forces 15 137 14 [1,3,0,6,11,0,0,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step29248 : Forces 15 137 14 [1,3,13,6,11,0,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29249 : Forces 15 137 14 [1,3,0,6,11,13,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step29250 : Forces 15 137 14 [1,3,0,6,11,0,13,8,10,12,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step29251 : Forces 15 137 14 [1,3,0,6,11,0,0,8,10,12,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18764 : Forces 15 137 13 [1,3,0,6,11,0,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29248⟩, True.intro⟩, True.intro⟩, step29249⟩, step29250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18765 : Forces 15 137 13 [1,3,0,6,11,0,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a4154c8314398834518828c2),(1,p 0x172d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step9800 : Forces 15 137 12 [1,3,0,6,11,0,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18761⟩, True.intro⟩, True.intro⟩, step18762⟩, step18763⟩, True.intro⟩, True.intro⟩, step18764⟩, step18765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18766 : Forces 15 137 13 [1,3,0,6,0,11,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18767 : Forces 15 137 13 [1,3,12,6,0,11,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18768 : Forces 15 137 13 [1,3,0,6,12,11,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step29252 : Forces 15 137 14 [1,3,0,6,0,11,12,8,10,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29253 : Forces 15 137 14 [1,3,13,6,0,11,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29254 : Forces 15 137 14 [1,3,0,6,13,11,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step29255 : Forces 15 137 14 [1,3,0,6,0,11,12,8,10,13,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step29256 : Forces 15 137 14 [1,3,0,6,0,11,12,8,10,0,13,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step18769 : Forces 15 137 13 [1,3,0,6,0,11,12,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29253⟩, True.intro⟩, step29254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29255⟩, step29256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29257 : Forces 15 137 14 [1,3,0,6,0,11,0,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29258 : Forces 15 137 14 [1,3,13,6,0,11,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29259 : Forces 15 137 14 [1,3,0,6,13,11,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38607 : Forces 15 137 16 [1,3,0,6,0,11,13,8,10,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38608 : Forces 15 137 16 [1,3,15,6,0,11,13,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step38609 : Forces 15 137 16 [1,3,0,6,15,11,13,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step38610 : Forces 15 137 16 [1,3,0,6,0,11,13,8,10,12,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35690 : Forces 15 137 15 [1,3,0,6,0,11,13,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38608⟩, True.intro⟩, step38609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29260 : Forces 15 137 14 [1,3,0,6,0,11,13,8,10,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35690
  decide +kernel

theorem step29261 : Forces 15 137 14 [1,3,0,6,0,11,0,8,10,12,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18770 : Forces 15 137 13 [1,3,0,6,0,11,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29258⟩, True.intro⟩, step29259⟩, True.intro⟩, step29260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18771 : Forces 15 137 13 [1,3,0,6,0,11,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9801 : Forces 15 137 12 [1,3,0,6,0,11,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18767⟩, True.intro⟩, step18768⟩, True.intro⟩, step18769⟩, True.intro⟩, True.intro⟩, step18770⟩, step18771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18772 : Forces 15 137 13 [1,3,0,6,0,0,11,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step18773 : Forces 15 137 13 [1,3,12,6,0,0,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18774 : Forces 15 137 13 [1,3,0,6,12,0,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step18775 : Forces 15 137 13 [1,3,0,6,0,12,11,8,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x1d74c5245a9029472239482c518828c2),(953,p 0xeae529229481e314824418820c2),(476,p 0xa528294a)] ?_
  decide +kernel

theorem step29262 : Forces 15 137 14 [1,3,0,6,0,0,11,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29263 : Forces 15 137 14 [1,3,13,6,0,0,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29264 : Forces 15 137 14 [1,3,0,6,13,0,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step29265 : Forces 15 137 14 [1,3,0,6,0,13,11,8,10,12,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x74e5a862d22d682239482c518828c2),(953,p 0x1d2d6a1a314824418820c2),(1428,p 0x294a)] ?_
  decide +kernel

theorem step29266 : Forces 15 137 14 [1,3,0,6,0,0,11,8,10,12,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step18776 : Forces 15 137 13 [1,3,0,6,0,0,11,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29263⟩, True.intro⟩, step29264⟩, step29265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18777 : Forces 15 137 13 [1,3,0,6,0,0,11,8,10,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a40a51c9a2394834518828c2),(1,p 0xb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step9802 : Forces 15 137 12 [1,3,0,6,0,0,11,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18773⟩, True.intro⟩, step18774⟩, step18775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18776⟩, step18777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18778 : Forces 15 137 13 [1,3,0,6,0,0,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step18779 : Forces 15 137 13 [1,3,12,6,0,0,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18780 : Forces 15 137 13 [1,3,0,6,12,0,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step29267 : Forces 15 137 14 [1,3,0,6,0,12,0,8,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29268 : Forces 15 137 14 [1,3,13,6,0,12,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step38611 : Forces 15 137 16 [1,3,0,6,13,12,0,8,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step38612 : Forces 15 137 16 [1,3,15,6,13,12,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step42079 : Forces 15 137 18 [1,3,0,6,13,12,15,8,10,11,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42080 : Forces 15 137 18 [1,3,17,6,13,12,15,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42081 : Forces 15 137 18 [1,3,0,6,13,12,15,8,10,11,17,9,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step40547 : Forces 15 137 17 [1,3,0,6,13,12,15,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step42079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38613 : Forces 15 137 16 [1,3,0,6,13,12,15,8,10,11,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40547
  decide +kernel

theorem step38614 : Forces 15 137 16 [1,3,0,6,13,12,0,8,10,11,15,9,5,2] [] Required := by
  refine collision 3 6 10 14 31 ?_
  decide +kernel

theorem step35691 : Forces 15 137 15 [1,3,0,6,13,12,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29269 : Forces 15 137 14 [1,3,0,6,13,12,0,8,10,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35691
  decide +kernel

theorem step29270 : Forces 15 137 14 [1,3,0,6,0,12,13,8,10,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29271 : Forces 15 137 14 [1,3,0,6,0,12,0,8,10,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18781 : Forces 15 137 13 [1,3,0,6,0,12,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29268⟩, True.intro⟩, step29269⟩, True.intro⟩, step29270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29272 : Forces 15 137 14 [1,3,0,6,0,0,12,8,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29273 : Forces 15 137 14 [1,3,13,6,0,0,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step38615 : Forces 15 137 16 [1,3,0,6,13,0,12,8,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step38616 : Forces 15 137 16 [1,3,15,6,13,0,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step42082 : Forces 15 137 18 [1,3,0,6,13,15,12,8,10,11,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42083 : Forces 15 137 18 [1,3,17,6,13,15,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42084 : Forces 15 137 18 [1,3,0,6,13,15,12,8,10,11,17,9,5,2] [] Required := by
  refine collision 4 6 9 11 28 ?_
  decide +kernel

theorem step40548 : Forces 15 137 17 [1,3,0,6,13,15,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step42082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38617 : Forces 15 137 16 [1,3,0,6,13,15,12,8,10,11,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40548
  decide +kernel

theorem step38618 : Forces 15 137 16 [1,3,0,6,13,0,12,8,10,11,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35692 : Forces 15 137 15 [1,3,0,6,13,0,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38616⟩, True.intro⟩, True.intro⟩, step38617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29274 : Forces 15 137 14 [1,3,0,6,13,0,12,8,10,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35692
  decide +kernel

theorem step38619 : Forces 15 137 16 [1,3,0,6,0,13,12,8,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38620 : Forces 15 137 16 [1,3,15,6,0,13,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step38621 : Forces 15 137 16 [1,3,0,6,15,13,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38622 : Forces 15 137 16 [1,3,0,6,0,13,12,8,10,11,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35693 : Forces 15 137 15 [1,3,0,6,0,13,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38620⟩, True.intro⟩, step38621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29275 : Forces 15 137 14 [1,3,0,6,0,13,12,8,10,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35693
  decide +kernel

theorem step29276 : Forces 15 137 14 [1,3,0,6,0,0,12,8,10,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18782 : Forces 15 137 13 [1,3,0,6,0,0,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29273⟩, True.intro⟩, step29274⟩, step29275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18783 : Forces 15 137 13 [1,3,0,6,0,0,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step9803 : Forces 15 137 12 [1,3,0,6,0,0,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18779⟩, True.intro⟩, step18780⟩, step18781⟩, step18782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9804 : Forces 15 137 12 [1,3,0,6,0,0,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a62922d482a9a2394834518828c2),(1,p 0x2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step4487 : Forces 15 137 11 [1,3,0,6,0,0,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9799⟩, True.intro⟩, step9800⟩, step9801⟩, step9802⟩, True.intro⟩, True.intro⟩, step9803⟩, step9804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9805 : Forces 15 137 12 [1,3,0,6,0,0,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step9806 : Forces 15 137 12 [1,3,11,6,0,0,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9807 : Forces 15 137 12 [1,3,0,6,11,0,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c9694154c8314398834518828c2),(1,p 0x74e5a8b9494154c8314398834518828c2)] ?_
  decide +kernel

theorem step18784 : Forces 15 137 13 [1,3,0,6,0,11,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18785 : Forces 15 137 13 [1,3,12,6,0,11,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18786 : Forces 15 137 13 [1,3,0,6,12,11,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step29277 : Forces 15 137 14 [1,3,0,6,0,11,12,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29278 : Forces 15 137 14 [1,3,13,6,0,11,12,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29279 : Forces 15 137 14 [1,3,0,6,13,11,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 51 [(3,p 0x74e5a8b96940a49c524c2c518828c2),(2,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x325ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step29280 : Forces 15 137 14 [1,3,0,6,0,11,12,8,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step29281 : Forces 15 137 14 [1,3,0,6,0,11,12,8,0,10,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step18787 : Forces 15 137 13 [1,3,0,6,0,11,12,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29278⟩, True.intro⟩, step29279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29280⟩, True.intro⟩, step29281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29282 : Forces 15 137 14 [1,3,0,6,0,11,0,8,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29283 : Forces 15 137 14 [1,3,13,6,0,11,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29284 : Forces 15 137 14 [1,3,0,6,13,11,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38623 : Forces 15 137 16 [1,3,0,6,0,11,13,8,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38624 : Forces 15 137 16 [1,3,15,6,0,11,13,8,12,10,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step38625 : Forces 15 137 16 [1,3,0,6,15,11,13,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step38626 : Forces 15 137 16 [1,3,0,6,0,11,13,8,12,10,15,9,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step35694 : Forces 15 137 15 [1,3,0,6,0,11,13,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38624⟩, True.intro⟩, step38625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29285 : Forces 15 137 14 [1,3,0,6,0,11,13,8,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35694
  decide +kernel

theorem step29286 : Forces 15 137 14 [1,3,0,6,0,11,0,8,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18788 : Forces 15 137 13 [1,3,0,6,0,11,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29283⟩, True.intro⟩, step29284⟩, True.intro⟩, step29285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18789 : Forces 15 137 13 [1,3,0,6,0,11,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9808 : Forces 15 137 12 [1,3,0,6,0,11,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18785⟩, True.intro⟩, step18786⟩, True.intro⟩, step18787⟩, True.intro⟩, step18788⟩, True.intro⟩, step18789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9809 : Forces 15 137 12 [1,3,0,6,0,0,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(208,p 0x74e5a8c96940a49c9a239482c518828c2),(625,p 0x74e5a8b94940a49c9a239482c518828c2),(417,p 0x74b5a8a94940949c89a314824418820c2),(417,p 0x94a4318c)] ?_
  decide +kernel

theorem step18790 : Forces 15 137 13 [1,3,0,6,0,0,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step18791 : Forces 15 137 13 [1,3,12,6,0,0,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step29287 : Forces 15 137 14 [1,3,0,6,12,0,0,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step29288 : Forces 15 137 14 [1,3,13,6,12,0,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step38627 : Forces 15 137 16 [1,3,0,6,12,13,0,8,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step38628 : Forces 15 137 16 [1,3,15,6,12,13,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step42085 : Forces 15 137 18 [1,3,0,6,12,13,15,8,11,10,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42086 : Forces 15 137 18 [1,3,17,6,12,13,15,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42087 : Forces 15 137 18 [1,3,0,6,12,13,15,8,11,10,17,9,5,2] [] Required := by
  refine collision 3 6 10 13 31 ?_
  decide +kernel

theorem step40549 : Forces 15 137 17 [1,3,0,6,12,13,15,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38629 : Forces 15 137 16 [1,3,0,6,12,13,15,8,11,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40549
  decide +kernel

theorem step38630 : Forces 15 137 16 [1,3,0,6,12,13,0,8,11,10,15,9,5,2] [] Required := by
  refine collision 3 6 10 14 31 ?_
  decide +kernel

theorem step35695 : Forces 15 137 15 [1,3,0,6,12,13,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29289 : Forces 15 137 14 [1,3,0,6,12,13,0,8,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35695
  decide +kernel

theorem step29290 : Forces 15 137 14 [1,3,0,6,12,0,13,8,11,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29291 : Forces 15 137 14 [1,3,0,6,12,0,0,8,11,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18792 : Forces 15 137 13 [1,3,0,6,12,0,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29288⟩, True.intro⟩, True.intro⟩, step29289⟩, step29290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29292 : Forces 15 137 14 [1,3,0,6,0,12,0,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29293 : Forces 15 137 14 [1,3,13,6,0,12,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29294 : Forces 15 137 14 [1,3,0,6,13,12,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29295 : Forces 15 137 14 [1,3,0,6,0,12,13,8,11,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29296 : Forces 15 137 14 [1,3,0,6,0,12,0,8,11,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18793 : Forces 15 137 13 [1,3,0,6,0,12,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29293⟩, True.intro⟩, step29294⟩, True.intro⟩, step29295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29297 : Forces 15 137 14 [1,3,0,6,0,0,12,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29298 : Forces 15 137 14 [1,3,13,6,0,0,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29299 : Forces 15 137 14 [1,3,0,6,13,0,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step38631 : Forces 15 137 16 [1,3,0,6,0,13,12,8,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38632 : Forces 15 137 16 [1,3,15,6,0,13,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step38633 : Forces 15 137 16 [1,3,0,6,15,13,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38634 : Forces 15 137 16 [1,3,0,6,0,13,12,8,11,10,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35696 : Forces 15 137 15 [1,3,0,6,0,13,12,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38632⟩, True.intro⟩, step38633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29300 : Forces 15 137 14 [1,3,0,6,0,13,12,8,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35696
  decide +kernel

theorem step29301 : Forces 15 137 14 [1,3,0,6,0,0,12,8,11,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18794 : Forces 15 137 13 [1,3,0,6,0,0,12,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29298⟩, True.intro⟩, step29299⟩, step29300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18795 : Forces 15 137 13 [1,3,0,6,0,0,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step9810 : Forces 15 137 12 [1,3,0,6,0,0,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18791⟩, True.intro⟩, step18792⟩, step18793⟩, step18794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9811 : Forces 15 137 12 [1,3,0,6,0,0,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4488 : Forces 15 137 11 [1,3,0,6,0,0,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step9805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9806⟩, True.intro⟩, step9807⟩, step9808⟩, step9809⟩, True.intro⟩, step9810⟩, True.intro⟩, step9811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4489 : Forces 15 137 11 [1,3,0,6,0,0,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x7592d282a9a2394834518828c2),(1,p 0x5d729282689e314824418820c2)] ?_
  decide +kernel

theorem step2210 : Forces 15 137 10 [1,3,0,6,0,0,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step4482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4483⟩, True.intro⟩, step4484⟩, step4485⟩, step4486⟩, True.intro⟩, step4487⟩, step4488⟩, step4489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2211 : Forces 15 137 10 [1,3,0,6,0,0,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa9a2394834518828c2),(2,p 0x75d5cb524aa689e314824418820c2),(2,p 0x1d5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step2212 : Forces 15 137 10 [1,3,9,6,0,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54d11ca40c51852882942),(2,p 0x75d5cb524aa689e3148),(2,p 0x1d5d529492689e314a)] ?_
  decide +kernel

theorem step2213 : Forces 15 137 10 [1,3,0,6,9,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(63,p 0x3aeba62925d54c9314418834618830c2),(696,p 0x3aeba62925d54c8314398834518828c2),(127,p 0x3aeb25a925554c831439882c518828c2),(127,p 0x3aeae5a9255344731439882c518828c2),(126,p 0x1ac60a52889e318c),(253,p 0xc6304210)] ?_
  decide +kernel

end Pure15L137
