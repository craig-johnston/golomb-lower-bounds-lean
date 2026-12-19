import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5666 : Forces 15 137 11 [1,3,0,0,0,0,0,6,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step5667 : Forces 15 137 11 [1,3,10,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step12962 : Forces 15 137 12 [1,3,0,10,0,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step12963 : Forces 15 137 12 [1,3,11,10,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step23328 : Forces 15 137 13 [1,3,0,10,11,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23329 : Forces 15 137 13 [1,3,12,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31814 : Forces 15 137 14 [1,3,0,10,11,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31815 : Forces 15 137 14 [1,3,13,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31816 : Forces 15 137 14 [1,3,0,10,11,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step31817 : Forces 15 137 14 [1,3,0,10,11,12,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step31818 : Forces 15 137 14 [1,3,0,10,11,12,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step23330 : Forces 15 137 13 [1,3,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31816⟩, True.intro⟩, step31817⟩, True.intro⟩, step31818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23331 : Forces 15 137 13 [1,3,0,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31819 : Forces 15 137 14 [1,3,0,10,11,0,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step31820 : Forces 15 137 14 [1,3,13,10,11,0,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39431 : Forces 15 137 16 [1,3,0,10,11,13,0,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39432 : Forces 15 137 16 [1,3,15,10,11,13,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39433 : Forces 15 137 16 [1,3,0,10,11,13,15,6,12,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step39434 : Forces 15 137 16 [1,3,0,10,11,13,0,6,12,8,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step36714 : Forces 15 137 15 [1,3,0,10,11,13,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31821 : Forces 15 137 14 [1,3,0,10,11,13,0,6,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36714
  decide +kernel

theorem step31822 : Forces 15 137 14 [1,3,0,10,11,0,13,6,12,8,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50b5a45ad04c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step31823 : Forces 15 137 14 [1,3,0,10,11,0,0,6,12,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step23332 : Forces 15 137 13 [1,3,0,10,11,0,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31820⟩, True.intro⟩, True.intro⟩, step31821⟩, step31822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23333 : Forces 15 137 13 [1,3,0,10,11,0,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step12964 : Forces 15 137 12 [1,3,0,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23329⟩, True.intro⟩, True.intro⟩, step23330⟩, step23331⟩, True.intro⟩, step23332⟩, True.intro⟩, step23333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23334 : Forces 15 137 13 [1,3,0,10,0,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23335 : Forces 15 137 13 [1,3,12,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31824 : Forces 15 137 14 [1,3,0,10,12,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31825 : Forces 15 137 14 [1,3,13,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31826 : Forces 15 137 14 [1,3,0,10,12,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step39435 : Forces 15 137 16 [1,3,0,10,12,11,0,6,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39436 : Forces 15 137 16 [1,3,15,10,12,11,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39437 : Forces 15 137 16 [1,3,0,10,12,11,15,6,13,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39438 : Forces 15 137 16 [1,3,0,10,12,11,0,6,13,8,15,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step36715 : Forces 15 137 15 [1,3,0,10,12,11,0,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31827 : Forces 15 137 14 [1,3,0,10,12,11,0,6,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36715
  decide +kernel

theorem step31828 : Forces 15 137 14 [1,3,0,10,12,11,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step23336 : Forces 15 137 13 [1,3,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31826⟩, True.intro⟩, step31827⟩, True.intro⟩, step31828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31829 : Forces 15 137 14 [1,3,0,10,0,11,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31830 : Forces 15 137 14 [1,3,13,10,0,11,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31831 : Forces 15 137 14 [1,3,0,10,13,11,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step39439 : Forces 15 137 16 [1,3,0,10,0,11,12,6,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39440 : Forces 15 137 16 [1,3,15,10,0,11,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step42261 : Forces 15 137 18 [1,3,0,10,15,11,12,6,13,8,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42262 : Forces 15 137 18 [1,3,17,10,15,11,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42263 : Forces 15 137 18 [1,3,0,10,15,11,12,6,13,8,17,9,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step41191 : Forces 15 137 17 [1,3,0,10,15,11,12,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39441 : Forces 15 137 16 [1,3,0,10,15,11,12,6,13,8,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41191
  decide +kernel

theorem step39442 : Forces 15 137 16 [1,3,0,10,0,11,12,6,13,8,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36716 : Forces 15 137 15 [1,3,0,10,0,11,12,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39440⟩, True.intro⟩, step39441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31832 : Forces 15 137 14 [1,3,0,10,0,11,12,6,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36716
  decide +kernel

theorem step31833 : Forces 15 137 14 [1,3,0,10,0,11,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step23337 : Forces 15 137 13 [1,3,0,10,0,11,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31830⟩, True.intro⟩, step31831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31832⟩, True.intro⟩, step31833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31834 : Forces 15 137 14 [1,3,0,10,0,11,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31835 : Forces 15 137 14 [1,3,13,10,0,11,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39443 : Forces 15 137 16 [1,3,0,10,13,11,0,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39444 : Forces 15 137 16 [1,3,15,10,13,11,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39445 : Forces 15 137 16 [1,3,0,10,13,11,15,6,12,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step39446 : Forces 15 137 16 [1,3,0,10,13,11,0,6,12,8,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step36717 : Forces 15 137 15 [1,3,0,10,13,11,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31836 : Forces 15 137 14 [1,3,0,10,13,11,0,6,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36717
  decide +kernel

theorem step39447 : Forces 15 137 16 [1,3,0,10,0,11,13,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39448 : Forces 15 137 16 [1,3,15,10,0,11,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39449 : Forces 15 137 16 [1,3,0,10,15,11,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 26 ?_
  decide +kernel

theorem step39450 : Forces 15 137 16 [1,3,0,10,0,11,13,6,12,8,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36718 : Forces 15 137 15 [1,3,0,10,0,11,13,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39448⟩, True.intro⟩, step39449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31837 : Forces 15 137 14 [1,3,0,10,0,11,13,6,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36718
  decide +kernel

theorem step31838 : Forces 15 137 14 [1,3,0,10,0,11,0,6,12,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23338 : Forces 15 137 13 [1,3,0,10,0,11,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31835⟩, True.intro⟩, step31836⟩, True.intro⟩, step31837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23339 : Forces 15 137 13 [1,3,0,10,0,11,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12965 : Forces 15 137 12 [1,3,0,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23335⟩, True.intro⟩, step23336⟩, True.intro⟩, step23337⟩, True.intro⟩, step23338⟩, True.intro⟩, step23339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23340 : Forces 15 137 13 [1,3,0,10,0,0,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step23341 : Forces 15 137 13 [1,3,12,10,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23342 : Forces 15 137 13 [1,3,0,10,12,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step31839 : Forces 15 137 14 [1,3,0,10,0,12,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31840 : Forces 15 137 14 [1,3,13,10,0,12,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31841 : Forces 15 137 14 [1,3,0,10,13,12,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step39451 : Forces 15 137 16 [1,3,0,10,0,12,11,6,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39452 : Forces 15 137 16 [1,3,15,10,0,12,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39453 : Forces 15 137 16 [1,3,0,10,15,12,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step39454 : Forces 15 137 16 [1,3,0,10,0,12,11,6,13,8,15,9,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step36719 : Forces 15 137 15 [1,3,0,10,0,12,11,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39452⟩, True.intro⟩, step39453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31842 : Forces 15 137 14 [1,3,0,10,0,12,11,6,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36719
  decide +kernel

theorem step31843 : Forces 15 137 14 [1,3,0,10,0,12,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step23343 : Forces 15 137 13 [1,3,0,10,0,12,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31840⟩, True.intro⟩, step31841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31842⟩, True.intro⟩, step31843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23344 : Forces 15 137 13 [1,3,0,10,0,0,11,6,12,8,0,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1d396a18b48b5a0aa239482c518828c2),(209,p 0x64b5a889a294824418820c2),(208,p 0xb5ac69629481c318818c2),(625,p 0x34529418c6)] ?_
  decide +kernel

theorem step23345 : Forces 15 137 13 [1,3,0,10,0,0,11,6,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step12966 : Forces 15 137 12 [1,3,0,10,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23341⟩, True.intro⟩, step23342⟩, step23343⟩, True.intro⟩, True.intro⟩, step23344⟩, True.intro⟩, step23345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23346 : Forces 15 137 13 [1,3,0,10,0,0,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step23347 : Forces 15 137 13 [1,3,12,10,0,0,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31844 : Forces 15 137 14 [1,3,0,10,12,0,0,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step31845 : Forces 15 137 14 [1,3,13,10,12,0,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31846 : Forces 15 137 14 [1,3,0,10,12,13,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step31847 : Forces 15 137 14 [1,3,0,10,12,0,13,6,11,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31848 : Forces 15 137 14 [1,3,0,10,12,0,0,6,11,8,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step23348 : Forces 15 137 13 [1,3,0,10,12,0,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31845⟩, True.intro⟩, True.intro⟩, step31846⟩, step31847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31849 : Forces 15 137 14 [1,3,0,10,0,12,0,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31850 : Forces 15 137 14 [1,3,13,10,0,12,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31851 : Forces 15 137 14 [1,3,0,10,13,12,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step31852 : Forces 15 137 14 [1,3,0,10,0,12,13,6,11,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31853 : Forces 15 137 14 [1,3,0,10,0,12,0,6,11,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23349 : Forces 15 137 13 [1,3,0,10,0,12,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31850⟩, True.intro⟩, step31851⟩, True.intro⟩, step31852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23350 : Forces 15 137 13 [1,3,0,10,0,0,12,6,11,8,0,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1d396a18b48b5a0aa239482c518828c2),(209,p 0x64b5a889a294824418820c2),(208,p 0xb5ac69629481c318818c2),(625,p 0x34529418c6)] ?_
  decide +kernel

theorem step23351 : Forces 15 137 13 [1,3,0,10,0,0,0,6,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step12967 : Forces 15 137 12 [1,3,0,10,0,0,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23347⟩, True.intro⟩, step23348⟩, step23349⟩, step23350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12968 : Forces 15 137 12 [1,3,0,10,0,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5668 : Forces 15 137 11 [1,3,0,10,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step12962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12963⟩, True.intro⟩, step12964⟩, step12965⟩, step12966⟩, True.intro⟩, step12967⟩, True.intro⟩, step12968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12969 : Forces 15 137 12 [1,3,0,0,10,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step12970 : Forces 15 137 12 [1,3,11,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step23352 : Forces 15 137 13 [1,3,0,11,10,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23353 : Forces 15 137 13 [1,3,12,11,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31854 : Forces 15 137 14 [1,3,0,11,10,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31855 : Forces 15 137 14 [1,3,13,11,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31856 : Forces 15 137 14 [1,3,0,11,10,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step31857 : Forces 15 137 14 [1,3,0,11,10,12,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step31858 : Forces 15 137 14 [1,3,0,11,10,12,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step23354 : Forces 15 137 13 [1,3,0,11,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31856⟩, True.intro⟩, step31857⟩, True.intro⟩, step31858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23355 : Forces 15 137 13 [1,3,0,11,10,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step31859 : Forces 15 137 14 [1,3,0,11,10,0,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step31860 : Forces 15 137 14 [1,3,13,11,10,0,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31861 : Forces 15 137 14 [1,3,0,11,10,13,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step31862 : Forces 15 137 14 [1,3,0,11,10,0,13,6,12,8,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50b5a45ad04c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step31863 : Forces 15 137 14 [1,3,0,11,10,0,0,6,12,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step23356 : Forces 15 137 13 [1,3,0,11,10,0,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31860⟩, True.intro⟩, True.intro⟩, step31861⟩, step31862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23357 : Forces 15 137 13 [1,3,0,11,10,0,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step12971 : Forces 15 137 12 [1,3,0,11,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23353⟩, True.intro⟩, True.intro⟩, step23354⟩, step23355⟩, True.intro⟩, step23356⟩, True.intro⟩, step23357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23358 : Forces 15 137 13 [1,3,0,0,10,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23359 : Forces 15 137 13 [1,3,12,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31864 : Forces 15 137 14 [1,3,0,12,10,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31865 : Forces 15 137 14 [1,3,13,12,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31866 : Forces 15 137 14 [1,3,0,12,10,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step31867 : Forces 15 137 14 [1,3,0,12,10,11,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31868 : Forces 15 137 14 [1,3,0,12,10,11,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step23360 : Forces 15 137 13 [1,3,0,12,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31866⟩, True.intro⟩, step31867⟩, True.intro⟩, step31868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31869 : Forces 15 137 14 [1,3,0,0,10,11,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31870 : Forces 15 137 14 [1,3,13,0,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31871 : Forces 15 137 14 [1,3,0,13,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step31872 : Forces 15 137 14 [1,3,0,0,10,11,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31873 : Forces 15 137 14 [1,3,0,0,10,11,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step23361 : Forces 15 137 13 [1,3,0,0,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31870⟩, step31871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31872⟩, True.intro⟩, step31873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23362 : Forces 15 137 13 [1,3,0,0,10,11,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(290,p 0x3a72d439691cb41728e614729134618830c2),(145,p 0x3a72d4396918b41528e612729134618830c2),(145,p 0x3a72d4396918b41528e612728f34618830c2),(1014,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step23363 : Forces 15 137 13 [1,3,0,0,10,11,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step12972 : Forces 15 137 12 [1,3,0,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23359⟩, step23360⟩, True.intro⟩, True.intro⟩, step23361⟩, True.intro⟩, step23362⟩, True.intro⟩, step23363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23364 : Forces 15 137 13 [1,3,0,0,10,0,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step23365 : Forces 15 137 13 [1,3,12,0,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23366 : Forces 15 137 13 [1,3,0,12,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step31874 : Forces 15 137 14 [1,3,0,0,10,12,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31875 : Forces 15 137 14 [1,3,13,0,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31876 : Forces 15 137 14 [1,3,0,13,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step31877 : Forces 15 137 14 [1,3,0,0,10,12,11,6,13,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d2316816b39134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step31878 : Forces 15 137 14 [1,3,0,0,10,12,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step23367 : Forces 15 137 13 [1,3,0,0,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31875⟩, step31876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31877⟩, True.intro⟩, step31878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23368 : Forces 15 137 13 [1,3,0,0,10,0,11,6,12,8,0,9,5,2] [] Required := by
  refine priced 9996 [(128,p 0x1d396a18b48b5a0a92628f2c518828c2),(257,p 0x1d396a18b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628f2c518828c2),(256,p 0x1d396a16b48b5a0990628d2c518828c2),(641,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step23369 : Forces 15 137 13 [1,3,0,0,10,0,11,6,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step12973 : Forces 15 137 12 [1,3,0,0,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23365⟩, step23366⟩, True.intro⟩, step23367⟩, True.intro⟩, True.intro⟩, step23368⟩, True.intro⟩, step23369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12974 : Forces 15 137 12 [1,3,0,0,10,0,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 10005 [(253,p 0x74e5a872d239682ea94629334618830c2),(50,p 0x74e5a872d235682aa92629134618830c2),(354,p 0x74e5a862d22d682a990628d2c518828c2),(1060,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step12975 : Forces 15 137 12 [1,3,0,0,10,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5669 : Forces 15 137 11 [1,3,0,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step12969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12970⟩, step12971⟩, True.intro⟩, step12972⟩, step12973⟩, True.intro⟩, step12974⟩, True.intro⟩, step12975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12976 : Forces 15 137 12 [1,3,0,0,0,10,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12977 : Forces 15 137 12 [1,3,11,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step23370 : Forces 15 137 13 [1,3,0,11,0,10,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23371 : Forces 15 137 13 [1,3,12,11,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31879 : Forces 15 137 14 [1,3,0,11,12,10,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31880 : Forces 15 137 14 [1,3,13,11,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31881 : Forces 15 137 14 [1,3,0,11,12,10,13,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step39455 : Forces 15 137 16 [1,3,0,11,12,10,0,6,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39456 : Forces 15 137 16 [1,3,15,11,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39457 : Forces 15 137 16 [1,3,0,11,12,10,15,6,13,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39458 : Forces 15 137 16 [1,3,0,11,12,10,0,6,13,8,15,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step36720 : Forces 15 137 15 [1,3,0,11,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31882 : Forces 15 137 14 [1,3,0,11,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36720
  decide +kernel

theorem step31883 : Forces 15 137 14 [1,3,0,11,12,10,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step23372 : Forces 15 137 13 [1,3,0,11,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31881⟩, True.intro⟩, step31882⟩, True.intro⟩, step31883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31884 : Forces 15 137 14 [1,3,0,11,0,10,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31885 : Forces 15 137 14 [1,3,13,11,0,10,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39459 : Forces 15 137 16 [1,3,0,11,13,10,12,6,0,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step39460 : Forces 15 137 16 [1,3,15,11,13,10,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step39461 : Forces 15 137 16 [1,3,0,11,13,10,12,6,15,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step39462 : Forces 15 137 16 [1,3,0,11,13,10,12,6,0,8,15,9,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step36721 : Forces 15 137 15 [1,3,0,11,13,10,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39461⟩, True.intro⟩, step39462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31886 : Forces 15 137 14 [1,3,0,11,13,10,12,6,0,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36721
  decide +kernel

theorem step39463 : Forces 15 137 16 [1,3,0,11,0,10,12,6,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39464 : Forces 15 137 16 [1,3,15,11,0,10,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step42264 : Forces 15 137 18 [1,3,0,11,15,10,12,6,13,8,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42265 : Forces 15 137 18 [1,3,17,11,15,10,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42266 : Forces 15 137 18 [1,3,0,11,15,10,12,6,13,8,17,9,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step41192 : Forces 15 137 17 [1,3,0,11,15,10,12,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39465 : Forces 15 137 16 [1,3,0,11,15,10,12,6,13,8,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41192
  decide +kernel

theorem step39466 : Forces 15 137 16 [1,3,0,11,0,10,12,6,13,8,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36722 : Forces 15 137 15 [1,3,0,11,0,10,12,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39464⟩, True.intro⟩, step39465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31887 : Forces 15 137 14 [1,3,0,11,0,10,12,6,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36722
  decide +kernel

theorem step31888 : Forces 15 137 14 [1,3,0,11,0,10,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step23373 : Forces 15 137 13 [1,3,0,11,0,10,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31885⟩, True.intro⟩, step31886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31887⟩, True.intro⟩, step31888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31889 : Forces 15 137 14 [1,3,0,11,0,10,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31890 : Forces 15 137 14 [1,3,13,11,0,10,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39467 : Forces 15 137 16 [1,3,0,11,13,10,0,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39468 : Forces 15 137 16 [1,3,15,11,13,10,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step42267 : Forces 15 137 18 [1,3,0,11,13,10,15,6,12,8,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42268 : Forces 15 137 18 [1,3,17,11,13,10,15,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42269 : Forces 15 137 18 [1,3,0,11,13,10,15,6,12,8,17,9,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step41193 : Forces 15 137 17 [1,3,0,11,13,10,15,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39469 : Forces 15 137 16 [1,3,0,11,13,10,15,6,12,8,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41193
  decide +kernel

theorem step39470 : Forces 15 137 16 [1,3,0,11,13,10,0,6,12,8,15,9,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step36723 : Forces 15 137 15 [1,3,0,11,13,10,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31891 : Forces 15 137 14 [1,3,0,11,13,10,0,6,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36723
  decide +kernel

theorem step39471 : Forces 15 137 16 [1,3,0,11,0,10,13,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39472 : Forces 15 137 16 [1,3,15,11,0,10,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step39473 : Forces 15 137 16 [1,3,0,11,15,10,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step39474 : Forces 15 137 16 [1,3,0,11,0,10,13,6,12,8,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36724 : Forces 15 137 15 [1,3,0,11,0,10,13,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39472⟩, True.intro⟩, step39473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31892 : Forces 15 137 14 [1,3,0,11,0,10,13,6,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36724
  decide +kernel

theorem step31893 : Forces 15 137 14 [1,3,0,11,0,10,0,6,12,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23374 : Forces 15 137 13 [1,3,0,11,0,10,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31890⟩, True.intro⟩, step31891⟩, True.intro⟩, step31892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23375 : Forces 15 137 13 [1,3,0,11,0,10,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12978 : Forces 15 137 12 [1,3,0,11,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23371⟩, True.intro⟩, step23372⟩, True.intro⟩, step23373⟩, True.intro⟩, step23374⟩, True.intro⟩, step23375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23376 : Forces 15 137 13 [1,3,0,0,11,10,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23377 : Forces 15 137 13 [1,3,12,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31894 : Forces 15 137 14 [1,3,0,12,11,10,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31895 : Forces 15 137 14 [1,3,13,12,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31896 : Forces 15 137 14 [1,3,0,12,11,10,13,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step31897 : Forces 15 137 14 [1,3,0,12,11,10,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31898 : Forces 15 137 14 [1,3,0,12,11,10,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step23378 : Forces 15 137 13 [1,3,0,12,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31896⟩, True.intro⟩, step31897⟩, True.intro⟩, step31898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31899 : Forces 15 137 14 [1,3,0,0,11,10,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31900 : Forces 15 137 14 [1,3,13,0,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39475 : Forces 15 137 16 [1,3,0,13,11,10,12,6,0,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step39476 : Forces 15 137 16 [1,3,15,13,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step39477 : Forces 15 137 16 [1,3,0,13,11,10,12,6,15,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39478 : Forces 15 137 16 [1,3,0,13,11,10,12,6,0,8,15,9,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step36725 : Forces 15 137 15 [1,3,0,13,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39477⟩, True.intro⟩, step39478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31901 : Forces 15 137 14 [1,3,0,13,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36725
  decide +kernel

theorem step31902 : Forces 15 137 14 [1,3,0,0,11,10,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31903 : Forces 15 137 14 [1,3,0,0,11,10,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step23379 : Forces 15 137 13 [1,3,0,0,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31900⟩, step31901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31902⟩, True.intro⟩, step31903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23380 : Forces 15 137 13 [1,3,0,0,11,10,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(666,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step23381 : Forces 15 137 13 [1,3,0,0,11,10,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step12979 : Forces 15 137 12 [1,3,0,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23377⟩, step23378⟩, True.intro⟩, True.intro⟩, step23379⟩, True.intro⟩, step23380⟩, True.intro⟩, step23381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23382 : Forces 15 137 13 [1,3,0,0,0,10,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step23383 : Forces 15 137 13 [1,3,12,0,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31904 : Forces 15 137 14 [1,3,0,12,0,10,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31905 : Forces 15 137 14 [1,3,13,12,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39479 : Forces 15 137 16 [1,3,0,12,13,10,11,6,0,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step39480 : Forces 15 137 16 [1,3,15,12,13,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step39481 : Forces 15 137 16 [1,3,0,12,13,10,11,6,15,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step39482 : Forces 15 137 16 [1,3,0,12,13,10,11,6,0,8,15,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step36726 : Forces 15 137 15 [1,3,0,12,13,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39481⟩, True.intro⟩, step39482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31906 : Forces 15 137 14 [1,3,0,12,13,10,11,6,0,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36726
  decide +kernel

theorem step31907 : Forces 15 137 14 [1,3,0,12,0,10,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step31908 : Forces 15 137 14 [1,3,0,12,0,10,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 13 27 ?_
  decide +kernel

theorem step23384 : Forces 15 137 13 [1,3,0,12,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31905⟩, True.intro⟩, step31906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31907⟩, True.intro⟩, step31908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31909 : Forces 15 137 14 [1,3,0,0,12,10,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31910 : Forces 15 137 14 [1,3,13,0,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39483 : Forces 15 137 16 [1,3,0,13,12,10,11,6,0,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step39484 : Forces 15 137 16 [1,3,15,13,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x3a72d454a4a04a4e),(417,p 0x1d2d6a2a5250),(1250,p 0x2d6b264a50),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step39485 : Forces 15 137 16 [1,3,0,13,12,10,11,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39486 : Forces 15 137 16 [1,3,0,13,12,10,11,6,0,8,15,9,5,2] [] Required := by
  refine collision 4 8 9 14 39 ?_
  decide +kernel

theorem step36727 : Forces 15 137 15 [1,3,0,13,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39485⟩, True.intro⟩, step39486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31911 : Forces 15 137 14 [1,3,0,13,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36727
  decide +kernel

theorem step31912 : Forces 15 137 14 [1,3,0,0,12,10,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step31913 : Forces 15 137 14 [1,3,0,0,12,10,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 13 27 ?_
  decide +kernel

theorem step23385 : Forces 15 137 13 [1,3,0,0,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31910⟩, step31911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31912⟩, True.intro⟩, step31913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23386 : Forces 15 137 13 [1,3,0,0,0,10,11,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step23387 : Forces 15 137 13 [1,3,0,0,0,10,11,6,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step12980 : Forces 15 137 12 [1,3,0,0,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23383⟩, step23384⟩, step23385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23386⟩, True.intro⟩, step23387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23388 : Forces 15 137 13 [1,3,0,0,0,10,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23389 : Forces 15 137 13 [1,3,12,0,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31914 : Forces 15 137 14 [1,3,0,12,0,10,0,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31915 : Forces 15 137 14 [1,3,13,12,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31916 : Forces 15 137 14 [1,3,0,12,13,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step31917 : Forces 15 137 14 [1,3,0,12,0,10,13,6,11,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31918 : Forces 15 137 14 [1,3,0,12,0,10,0,6,11,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23390 : Forces 15 137 13 [1,3,0,12,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31915⟩, True.intro⟩, step31916⟩, True.intro⟩, step31917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23391 : Forces 15 137 13 [1,3,0,0,12,10,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23392 : Forces 15 137 13 [1,3,0,0,0,10,12,6,11,8,0,9,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step23393 : Forces 15 137 13 [1,3,0,0,0,10,0,6,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step12981 : Forces 15 137 12 [1,3,0,0,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step23388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23389⟩, step23390⟩, step23391⟩, True.intro⟩, step23392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12982 : Forces 15 137 12 [1,3,0,0,0,10,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5670 : Forces 15 137 11 [1,3,0,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step12976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12977⟩, step12978⟩, step12979⟩, True.intro⟩, step12980⟩, True.intro⟩, step12981⟩, True.intro⟩, step12982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5671 : Forces 15 137 11 [1,3,0,0,0,0,10,6,0,8,0,9,5,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step5672 : Forces 15 137 11 [1,3,0,0,0,0,0,6,10,8,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step5673 : Forces 15 137 11 [1,3,0,0,0,0,0,6,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x325a5055344f34518828c2),(2,p 0x2e52504d13cd24418820c2),(2,p 0x2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2480 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step5666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5667⟩, step5668⟩, step5669⟩, step5670⟩, step5671⟩, True.intro⟩, step5672⟩, True.intro⟩, step5673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2481 : Forces 15 137 10 [1,3,0,0,0,0,0,6,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a5055344f34518828c2),(2,p 0x74e62cbae52504d13cd24418820c2),(2,p 0xe630aaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2482 : Forces 15 137 10 [1,3,9,0,0,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 9999 [(156,p 0x3a73167572d282a9a268a41852082902),(625,p 0x3a73167572d28269a268a41852082902),(156,p 0x3a73166572d28269a268a41852082902),(313,p 0x3a73165d729282689e58841842082102),(156,p 0x154c94a089a294a),(157,p 0x94a479a294a)] ?_
  decide +kernel

theorem step2483 : Forces 15 137 10 [1,3,0,9,0,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167592d282a9a2394834518828c2),(1,p 0x3a73165d729282689e314824418820c2)] ?_
  decide +kernel

end Pure15L137
