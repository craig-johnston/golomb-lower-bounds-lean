import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4650 : Forces 15 137 11 [1,3,0,0,6,0,8,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10246 : Forces 15 137 12 [1,3,10,0,6,0,8,0,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step10247 : Forces 15 137 12 [1,3,10,11,6,0,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step10248 : Forces 15 137 12 [1,3,10,0,6,11,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cc59d657290712830941478c41852082902),(238,p 0xe9cc59d5d7290712830841478c41852082902),(476,p 0xe9cc59d5d5250712830841478a41852082902),(1191,p 0xc630aa64210)] ?_
  decide +kernel

theorem step10249 : Forces 15 137 12 [1,3,10,0,6,0,8,11,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0xe9cc59d5cb4a0524e4c831468a41852082902),(741,p 0xe9cc5995ca4a04a4e44831468a41852082902),(1482,p 0x63185494a4318c),(370,p 0x5494a4318c)] ?_
  decide +kernel

theorem step19510 : Forces 15 137 13 [1,3,10,0,6,0,8,0,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19511 : Forces 15 137 13 [1,3,10,12,6,0,8,0,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step19512 : Forces 15 137 13 [1,3,10,0,6,12,8,0,11,0,9,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x74e62ce98a497290712830941478c41862083102),(238,p 0x74e62cb94a4932107162106),(1429,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step19513 : Forces 15 137 13 [1,3,10,0,6,0,8,12,11,0,9,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x74e62ce96a48b520528e4c831468a41852082902),(741,p 0x3a731664b524529044831468a41852082902),(1482,p 0x18c60a528318c),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step19514 : Forces 15 137 13 [1,3,10,0,6,0,8,0,11,12,9,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731431892e520e4c831478c41852082902),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19515 : Forces 15 137 13 [1,3,10,0,6,0,8,0,11,0,9,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10250 : Forces 15 137 12 [1,3,10,0,6,0,8,0,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19511⟩, True.intro⟩, step19512⟩, True.intro⟩, step19513⟩, True.intro⟩, step19514⟩, True.intro⟩, step19515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10251 : Forces 15 137 12 [1,3,10,0,6,0,8,0,0,11,9,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step10252 : Forces 15 137 12 [1,3,10,0,6,0,8,0,0,0,9,11,5,2] [] Required := by
  refine priced 10000 [(714,p 0x32ba64a0e3c731458a41842082102),(1429,p 0xbaa990838f1cc5162106),(1428,p 0xaa689083863182108)] ?_
  decide +kernel

theorem step4651 : Forces 15 137 11 [1,3,10,0,6,0,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10247⟩, True.intro⟩, step10248⟩, True.intro⟩, step10249⟩, step10250⟩, step10251⟩, True.intro⟩, step10252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4652 : Forces 15 137 11 [1,3,0,10,6,0,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b32ba64a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step4653 : Forces 15 137 11 [1,3,0,0,6,10,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d398b3acae520e250612828f34618830c2),(238,p 0x1d398b3acae520e250612828f2c518828c2),(715,p 0x74c62cbaa990838b1c318818c2)] ?_
  decide +kernel

theorem step10253 : Forces 15 137 12 [1,3,0,0,6,0,8,10,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c990628f34518828c2),(2,p 0x1d398b2eb94940949c88e628d24418820c2),(2,p 0x1cc6155494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19516 : Forces 15 137 13 [1,3,11,0,6,0,8,10,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e4c831478c41852082902),(2,p 0xe9cc5975ca4a04a4e44731468841842082102),(2,p 0xe630aaa4a503c63142108)] ?_
  decide +kernel

theorem step19517 : Forces 15 137 13 [1,3,11,12,6,0,8,10,0,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19518 : Forces 15 137 13 [1,3,11,0,6,12,8,10,0,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step29805 : Forces 15 137 14 [1,3,11,0,6,0,8,10,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29806 : Forces 15 137 14 [1,3,11,13,6,0,8,10,12,0,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step29807 : Forces 15 137 14 [1,3,11,0,6,13,8,10,12,0,9,0,5,2] [] Required := by
  refine priced 10003 [(870,p 0xe9cc59d2d4916a40a51c78a41852082902),(87,p 0x74e62cc96a48a52068a41852082902),(260,p 0x3a73165ca5242908)] ?_
  decide +kernel

theorem step29808 : Forces 15 137 14 [1,3,11,0,6,0,8,10,12,13,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step29809 : Forces 15 137 14 [1,3,11,0,6,0,8,10,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step19519 : Forces 15 137 13 [1,3,11,0,6,0,8,10,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29806⟩, True.intro⟩, step29807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29808⟩, True.intro⟩, step29809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19520 : Forces 15 137 13 [1,3,11,0,6,0,8,10,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step19521 : Forces 15 137 13 [1,3,11,0,6,0,8,10,0,0,9,12,5,2] [] Required := by
  refine priced 50 [(1,p 0x1d64b4a0524e4c831468a41852082902),(3,p 0x195ca4a04a4e44831468a41852082902),(1,p 0x175494a04a4e3c63142908),(6,p 0xbaa4a503c63142908)] ?_
  decide +kernel

theorem step10254 : Forces 15 137 12 [1,3,11,0,6,0,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19517⟩, True.intro⟩, step19518⟩, True.intro⟩, True.intro⟩, step19519⟩, step19520⟩, True.intro⟩, step19521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10255 : Forces 15 137 12 [1,3,0,11,6,0,8,10,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d64b4a0524e4c8314398834518828c2),(257,p 0xe9cc5995ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10256 : Forces 15 137 12 [1,3,0,0,6,11,8,10,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xe9cc59d64b4a0524e252612928f34618830c2),(371,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(740,p 0x1d318b2ea92940b1c318818c2)] ?_
  decide +kernel

theorem step19522 : Forces 15 137 13 [1,3,0,0,6,0,8,10,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29810 : Forces 15 137 14 [1,3,12,0,6,0,8,10,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29811 : Forces 15 137 14 [1,3,12,13,6,0,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step29812 : Forces 15 137 14 [1,3,12,0,6,13,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29813 : Forces 15 137 14 [1,3,12,0,6,0,8,10,11,13,9,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29814 : Forces 15 137 14 [1,3,12,0,6,0,8,10,11,0,9,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step19523 : Forces 15 137 13 [1,3,12,0,6,0,8,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29811⟩, True.intro⟩, step29812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29813⟩, True.intro⟩, step29814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19524 : Forces 15 137 13 [1,3,0,12,6,0,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19525 : Forces 15 137 13 [1,3,0,0,6,12,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19526 : Forces 15 137 13 [1,3,0,0,6,0,8,10,11,12,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step19527 : Forces 15 137 13 [1,3,0,0,6,0,8,10,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step10257 : Forces 15 137 12 [1,3,0,0,6,0,8,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19523⟩, step19524⟩, True.intro⟩, step19525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19526⟩, True.intro⟩, step19527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10258 : Forces 15 137 12 [1,3,0,0,6,0,8,10,0,11,9,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cc58e628b96940a49c990628f2c518828c2),(477,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10259 : Forces 15 137 12 [1,3,0,0,6,0,8,10,0,0,9,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4654 : Forces 15 137 11 [1,3,0,0,6,0,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10254⟩, step10255⟩, True.intro⟩, step10256⟩, True.intro⟩, True.intro⟩, step10257⟩, step10258⟩, True.intro⟩, step10259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10260 : Forces 15 137 12 [1,3,0,0,6,0,8,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19528 : Forces 15 137 13 [1,3,11,0,6,0,8,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19529 : Forces 15 137 13 [1,3,11,12,6,0,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step29815 : Forces 15 137 14 [1,3,11,0,6,12,8,0,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29816 : Forces 15 137 14 [1,3,11,13,6,12,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step40630 : Forces 15 137 17 [1,3,11,0,6,12,8,13,10,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40631 : Forces 15 137 17 [1,3,11,16,6,12,8,13,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step40632 : Forces 15 137 17 [1,3,11,0,6,12,8,13,10,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step40633 : Forces 15 137 17 [1,3,11,0,6,12,8,13,10,0,9,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38790 : Forces 15 137 16 [1,3,11,0,6,12,8,13,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40632⟩, True.intro⟩, step40633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35967 : Forces 15 137 15 [1,3,11,0,6,12,8,13,10,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38790
  decide +kernel

theorem step29817 : Forces 15 137 14 [1,3,11,0,6,12,8,13,10,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step35967
  decide +kernel

theorem step29818 : Forces 15 137 14 [1,3,11,0,6,12,8,0,10,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step29819 : Forces 15 137 14 [1,3,11,0,6,12,8,0,10,0,9,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step19530 : Forces 15 137 13 [1,3,11,0,6,12,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29817⟩, True.intro⟩, step29818⟩, True.intro⟩, step29819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29820 : Forces 15 137 14 [1,3,11,0,6,0,8,12,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29821 : Forces 15 137 14 [1,3,11,13,6,0,8,12,10,0,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step40634 : Forces 15 137 17 [1,3,11,0,6,13,8,12,10,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40635 : Forces 15 137 17 [1,3,11,16,6,13,8,12,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step42129 : Forces 15 137 18 [1,3,11,0,6,13,8,12,10,16,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42130 : Forces 15 137 18 [1,3,11,17,6,13,8,12,10,16,9,0,5,2] [] Required := by
  refine collision 2 6 7 11 47 ?_
  decide +kernel

theorem step42131 : Forces 15 137 18 [1,3,11,0,6,13,8,12,10,16,9,17,5,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step40636 : Forces 15 137 17 [1,3,11,0,6,13,8,12,10,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40637 : Forces 15 137 17 [1,3,11,0,6,13,8,12,10,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step38791 : Forces 15 137 16 [1,3,11,0,6,13,8,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40636⟩, True.intro⟩, step40637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35968 : Forces 15 137 15 [1,3,11,0,6,13,8,12,10,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38791
  decide +kernel

theorem step29822 : Forces 15 137 14 [1,3,11,0,6,13,8,12,10,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step35968
  decide +kernel

theorem step29823 : Forces 15 137 14 [1,3,11,0,6,0,8,12,10,13,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step29824 : Forces 15 137 14 [1,3,11,0,6,0,8,12,10,0,9,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19531 : Forces 15 137 13 [1,3,11,0,6,0,8,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29821⟩, True.intro⟩, step29822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29823⟩, True.intro⟩, step29824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19532 : Forces 15 137 13 [1,3,11,0,6,0,8,0,10,12,9,0,5,2] [] Required := by
  refine priced 9999 [(351,p 0x74e62c731439892e5a0e54931478c41862083102),(175,p 0x74e62c731439892e520e4c831478c41852082902),(351,p 0x74e62c731431892e520e4c831478a41852082902),(176,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19533 : Forces 15 137 13 [1,3,11,0,6,0,8,0,10,0,9,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10261 : Forces 15 137 12 [1,3,11,0,6,0,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19529⟩, True.intro⟩, step19530⟩, True.intro⟩, step19531⟩, True.intro⟩, step19532⟩, True.intro⟩, step19533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10262 : Forces 15 137 12 [1,3,0,11,6,0,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19534 : Forces 15 137 13 [1,3,0,0,6,11,8,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step29825 : Forces 15 137 14 [1,3,12,0,6,11,8,0,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29826 : Forces 15 137 14 [1,3,12,13,6,11,8,0,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step35969 : Forces 15 137 15 [1,3,12,0,6,11,8,13,10,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35970 : Forces 15 137 15 [1,3,12,14,6,11,8,13,10,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step35971 : Forces 15 137 15 [1,3,12,0,6,11,8,13,10,14,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step35972 : Forces 15 137 15 [1,3,12,0,6,11,8,13,10,0,9,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step29827 : Forces 15 137 14 [1,3,12,0,6,11,8,13,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step35969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35971⟩, True.intro⟩, step35972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29828 : Forces 15 137 14 [1,3,12,0,6,11,8,0,10,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step29829 : Forces 15 137 14 [1,3,12,0,6,11,8,0,10,0,9,13,5,2] [] Required := by
  refine priced 9998 [(526,p 0xe9ca497290712830941478c41862083102),(1053,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step19535 : Forces 15 137 13 [1,3,12,0,6,11,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29827⟩, True.intro⟩, step29828⟩, True.intro⟩, step29829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19536 : Forces 15 137 13 [1,3,0,12,6,11,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 15 [(1,p 0x74e62ce9ca4972d071483094144a083c718838c2)] ?_
  decide +kernel

theorem step19537 : Forces 15 137 13 [1,3,0,0,6,11,8,12,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3a62922d4814a38f34518828c2),(143,p 0x1d398b365a922d4814a38f34518828c2),(286,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19538 : Forces 15 137 13 [1,3,0,0,6,11,8,0,10,12,9,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62c731439892e5a0e29061482913c618830c2),(625,p 0x74e62c731439892e520e250612828f34518828c2)] ?_
  decide +kernel

theorem step19539 : Forces 15 137 13 [1,3,0,0,6,11,8,0,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step10263 : Forces 15 137 12 [1,3,0,0,6,11,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19535⟩, step19536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19537⟩, True.intro⟩, step19538⟩, True.intro⟩, step19539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19540 : Forces 15 137 13 [1,3,0,0,6,0,8,11,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29830 : Forces 15 137 14 [1,3,12,0,6,0,8,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29831 : Forces 15 137 14 [1,3,12,13,6,0,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step29832 : Forces 15 137 14 [1,3,12,0,6,13,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29833 : Forces 15 137 14 [1,3,12,0,6,0,8,11,10,13,9,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29834 : Forces 15 137 14 [1,3,12,0,6,0,8,11,10,0,9,13,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step19541 : Forces 15 137 13 [1,3,12,0,6,0,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step29830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29831⟩, True.intro⟩, step29832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29833⟩, True.intro⟩, step29834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19542 : Forces 15 137 13 [1,3,0,12,6,0,8,11,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step19543 : Forces 15 137 13 [1,3,0,0,6,12,8,11,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3a62922d4814a38f34518828c2),(143,p 0x1d398b365a922d4814a38f34518828c2),(286,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19544 : Forces 15 137 13 [1,3,0,0,6,0,8,11,10,12,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step19545 : Forces 15 137 13 [1,3,0,0,6,0,8,11,10,0,9,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10264 : Forces 15 137 12 [1,3,0,0,6,0,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step19540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19541⟩, step19542⟩, True.intro⟩, step19543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19544⟩, True.intro⟩, step19545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10265 : Forces 15 137 12 [1,3,0,0,6,0,8,0,10,11,9,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10266 : Forces 15 137 12 [1,3,0,0,6,0,8,0,10,0,9,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4655 : Forces 15 137 11 [1,3,0,0,6,0,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10261⟩, step10262⟩, True.intro⟩, step10263⟩, True.intro⟩, step10264⟩, True.intro⟩, step10265⟩, True.intro⟩, step10266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4656 : Forces 15 137 11 [1,3,0,0,6,0,8,0,0,10,9,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b1cc5195ca41c990628f34518828c2),(645,p 0x1d398b1cc5195ca41c990628f2c518828c2),(322,p 0x18c61321081e318a1c318818c2)] ?_
  decide +kernel

theorem step4657 : Forces 15 137 11 [1,3,0,0,6,0,8,0,0,0,9,10,5,2] [] Required := by
  refine priced 10002 [(455,p 0x7595ca41c990628f34518828c2),(454,p 0x75754941c990628d2c518828c2),(455,p 0x5d54c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2254 : Forces 15 137 10 [1,3,0,0,6,0,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step4650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4651⟩, step4652⟩, True.intro⟩, step4653⟩, True.intro⟩, step4654⟩, step4655⟩, step4656⟩, True.intro⟩, step4657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2255 : Forces 15 137 10 [1,3,0,0,6,0,8,0,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2256 : Forces 15 137 10 [1,3,0,0,6,0,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a990628f34518828c2),(2,p 0x75d5d729282688e628d24418820c2),(2,p 0x75755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step2257 : Forces 15 137 10 [1,3,9,0,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x3aebac9694154c931478c41862083102),(164,p 0x3aebab9694154c831468c41852082902),(164,p 0x3aebab9694154c831468a41852082902),(164,p 0x3aeb6b9694154c831468a41852082902),(328,p 0x3aeb2b94941344831468a41852082902),(327,p 0x3abaaa9294113463142108),(820,p 0x195d525291e318c)] ?_
  decide +kernel

theorem step2258 : Forces 15 137 10 [1,3,0,9,6,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 204 [(1,p 0x3aebac969415549314498834618830c2),(2,p 0x3aebac9694154c8314418834518828c2),(13,p 0x3aebac9694154c8314398834518828c2),(2,p 0x3aeb2b9494154c831439882c518828c2),(1,p 0x3aeaeb94941344731431882c518828c2),(1,p 0x3adaea94941344731431882c518828c2),(1,p 0x3adaea949413447314318824418820c2)] ?_
  decide +kernel

theorem step4658 : Forces 15 137 11 [1,3,0,0,6,9,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e610728f34518828c2),(2,p 0x3aeaeb94941320e60e728d24418820c2),(2,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step4659 : Forces 15 137 11 [1,3,10,0,6,9,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x1d75d64b4a0a92730939468c41862083102),(465,p 0x1d7595ca4a0990730839468a41852082902),(233,p 0xeaeaaa4a504473982108),(1395,p 0x6575494a439ce)] ?_
  decide +kernel

theorem step4660 : Forces 15 137 11 [1,3,0,10,6,9,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d64b4a0a92730939441c834618830c2),(2,p 0x1d75d64b4a0a92730839439c834518828c2),(1,p 0x1d75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step4661 : Forces 15 137 11 [1,3,0,0,6,9,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step10267 : Forces 15 137 12 [1,3,0,0,6,9,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step10268 : Forces 15 137 12 [1,3,11,0,6,9,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10269 : Forces 15 137 12 [1,3,0,11,6,9,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(390,p 0xebae98a48b520a94730939441c834618830c2),(65,p 0xebae98a48b520a92730839439c834618830c2),(389,p 0xebae98a48b520a92730839439c834518828c2),(65,p 0x75d5cb52452904c839839ca34518828c2)] ?_
  decide +kernel

theorem step10270 : Forces 15 137 12 [1,3,0,0,6,9,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step10271 : Forces 15 137 12 [1,3,0,0,6,9,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step19546 : Forces 15 137 13 [1,3,0,0,6,9,0,8,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19547 : Forces 15 137 13 [1,3,12,0,6,9,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step19548 : Forces 15 137 13 [1,3,0,12,6,9,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19549 : Forces 15 137 13 [1,3,0,0,6,9,12,8,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3a731674c5245a90294714a30f34618830c2),(666,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19550 : Forces 15 137 13 [1,3,0,0,6,9,0,8,10,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step29835 : Forces 15 137 14 [1,3,0,0,6,9,0,8,10,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step29836 : Forces 15 137 14 [1,3,13,0,6,9,0,8,10,0,11,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step29837 : Forces 15 137 14 [1,3,0,13,6,9,0,8,10,0,11,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step29838 : Forces 15 137 14 [1,3,0,0,6,9,13,8,10,0,11,12,5,2] [] Required := by
  refine collision 5 8 10 14 30 ?_
  decide +kernel

theorem step29839 : Forces 15 137 14 [1,3,0,0,6,9,0,8,10,13,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step19551 : Forces 15 137 13 [1,3,0,0,6,9,0,8,10,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step29835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29836⟩, step29837⟩, True.intro⟩, True.intro⟩, step29838⟩, True.intro⟩, True.intro⟩, step29839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10272 : Forces 15 137 12 [1,3,0,0,6,9,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19547⟩, step19548⟩, True.intro⟩, True.intro⟩, step19549⟩, True.intro⟩, True.intro⟩, step19550⟩, True.intro⟩, step19551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10273 : Forces 15 137 12 [1,3,0,0,6,9,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4662 : Forces 15 137 11 [1,3,0,0,6,9,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10268⟩, step10269⟩, True.intro⟩, True.intro⟩, step10270⟩, True.intro⟩, True.intro⟩, step10271⟩, step10272⟩, step10273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10274 : Forces 15 137 12 [1,3,0,0,6,9,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10275 : Forces 15 137 12 [1,3,11,0,6,9,0,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10276 : Forces 15 137 12 [1,3,0,11,6,9,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step10277 : Forces 15 137 12 [1,3,0,0,6,9,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a2e5a50292712930f2c518828c2),(834,p 0x1d5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10278 : Forces 15 137 12 [1,3,0,0,6,9,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step10279 : Forces 15 137 12 [1,3,0,0,6,9,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step19552 : Forces 15 137 13 [1,3,0,0,6,9,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step19553 : Forces 15 137 13 [1,3,12,0,6,9,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19554 : Forces 15 137 13 [1,3,0,12,6,9,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19555 : Forces 15 137 13 [1,3,0,0,6,9,12,8,0,10,0,11,5,2] [] Required := by
  refine priced 10006 [(556,p 0x3a72d464b4a0524e292612929134618830c2),(925,p 0x6cb5a8a92940b1c318818c2),(186,p 0xb5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step19556 : Forces 15 137 13 [1,3,0,0,6,9,0,8,12,10,0,11,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612728f34618830c2),(666,p 0xb5ac88e730b1c318818c2)] ?_
  decide +kernel

theorem step19557 : Forces 15 137 13 [1,3,0,0,6,9,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10280 : Forces 15 137 12 [1,3,0,0,6,9,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step19552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19553⟩, step19554⟩, True.intro⟩, True.intro⟩, step19555⟩, True.intro⟩, step19556⟩, True.intro⟩, step19557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4663 : Forces 15 137 11 [1,3,0,0,6,9,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10275⟩, step10276⟩, True.intro⟩, True.intro⟩, step10277⟩, True.intro⟩, step10278⟩, True.intro⟩, step10279⟩, step10280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10281 : Forces 15 137 12 [1,3,0,0,6,9,0,8,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10282 : Forces 15 137 12 [1,3,11,0,6,9,0,8,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10283 : Forces 15 137 12 [1,3,0,11,6,9,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10284 : Forces 15 137 12 [1,3,0,0,6,9,11,8,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xe9cc59d64b4a0524e252612928f34618830c2),(371,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(740,p 0x1d318b2ea92940b1c318818c2)] ?_
  decide +kernel

theorem step19558 : Forces 15 137 13 [1,3,0,0,6,9,0,8,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step19559 : Forces 15 137 13 [1,3,12,0,6,9,0,8,11,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step19560 : Forces 15 137 13 [1,3,0,12,6,9,0,8,11,0,10,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x74e62ce98a48b520a92730939439c834618830c2),(454,p 0x74e62ce98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step19561 : Forces 15 137 13 [1,3,0,0,6,9,12,8,11,0,10,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3a62922d4814a38f34518828c2),(143,p 0x1d398b365a922d4814a38f34518828c2),(286,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19562 : Forces 15 137 13 [1,3,0,0,6,9,0,8,11,12,10,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step19563 : Forces 15 137 13 [1,3,0,0,6,9,0,8,11,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10285 : Forces 15 137 12 [1,3,0,0,6,9,0,8,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19559⟩, step19560⟩, True.intro⟩, True.intro⟩, step19561⟩, True.intro⟩, True.intro⟩, step19562⟩, True.intro⟩, step19563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10286 : Forces 15 137 12 [1,3,0,0,6,9,0,8,0,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step10287 : Forces 15 137 12 [1,3,0,0,6,9,0,8,0,0,10,11,5,2] [] Required := by
  refine priced 10005 [(226,p 0x3ae96941524e612729134618830c2),(75,p 0x3ac96941524e612729134618830c2),(225,p 0x3ac96941524e612728f34618830c2),(76,p 0x3ac96941524e610728f34518828c2),(75,p 0x2ea92941320e60e728d1c318818c2),(902,p 0x175494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4664 : Forces 15 137 11 [1,3,0,0,6,9,0,8,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10282⟩, step10283⟩, True.intro⟩, True.intro⟩, step10284⟩, True.intro⟩, step10285⟩, step10286⟩, True.intro⟩, step10287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4665 : Forces 15 137 11 [1,3,0,0,6,9,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step2259 : Forces 15 137 10 [1,3,0,0,6,9,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4659⟩, step4660⟩, True.intro⟩, True.intro⟩, step4661⟩, True.intro⟩, step4662⟩, step4663⟩, step4664⟩, step4665⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
