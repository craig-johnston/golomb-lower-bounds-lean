import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6098 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step6099 : Forces 15 137 11 [1,3,10,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step14117 : Forces 15 137 12 [1,3,0,10,0,0,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14118 : Forces 15 137 12 [1,3,11,10,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25156 : Forces 15 137 13 [1,3,0,10,11,0,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25157 : Forces 15 137 13 [1,3,12,10,11,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25158 : Forces 15 137 13 [1,3,0,10,11,12,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step25159 : Forces 15 137 13 [1,3,0,10,11,0,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37452 : Forces 15 137 15 [1,3,0,10,11,0,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37453 : Forces 15 137 15 [1,3,14,10,11,0,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41566 : Forces 15 137 17 [1,3,0,10,11,14,9,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41567 : Forces 15 137 17 [1,3,16,10,11,14,9,0,6,12,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x74e5a862d254a41c4a0c),(1667,p 0xb5ac4a10)] ?_
  decide +kernel

theorem step41568 : Forces 15 137 17 [1,3,0,10,11,14,9,16,6,12,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step41569 : Forces 15 137 17 [1,3,0,10,11,14,9,0,6,12,16,8,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step39894 : Forces 15 137 16 [1,3,0,10,11,14,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41568⟩, True.intro⟩, True.intro⟩, step41569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37454 : Forces 15 137 15 [1,3,0,10,11,14,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39894
  decide +kernel

theorem step41570 : Forces 15 137 17 [1,3,0,10,11,0,9,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41571 : Forces 15 137 17 [1,3,16,10,11,0,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42370 : Forces 15 137 18 [1,3,0,10,11,16,9,14,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42371 : Forces 15 137 18 [1,3,17,10,11,16,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42372 : Forces 15 137 18 [1,3,0,10,11,16,9,14,6,12,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step41572 : Forces 15 137 17 [1,3,0,10,11,16,9,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41573 : Forces 15 137 17 [1,3,0,10,11,0,9,14,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step39895 : Forces 15 137 16 [1,3,0,10,11,0,9,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41571⟩, True.intro⟩, True.intro⟩, step41572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37455 : Forces 15 137 15 [1,3,0,10,11,0,9,14,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39895
  decide +kernel

theorem step37456 : Forces 15 137 15 [1,3,0,10,11,0,9,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33061 : Forces 15 137 14 [1,3,0,10,11,0,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37453⟩, True.intro⟩, True.intro⟩, step37454⟩, True.intro⟩, step37455⟩, True.intro⟩, True.intro⟩, step37456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25160 : Forces 15 137 13 [1,3,0,10,11,0,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33061
  decide +kernel

theorem step25161 : Forces 15 137 13 [1,3,0,10,11,0,9,0,6,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d39492e520e4c9314398834518828c2),(1,p 0x172949264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step14119 : Forces 15 137 12 [1,3,0,10,11,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25157⟩, True.intro⟩, True.intro⟩, step25158⟩, True.intro⟩, step25159⟩, True.intro⟩, step25160⟩, step25161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25162 : Forces 15 137 13 [1,3,0,10,0,11,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25163 : Forces 15 137 13 [1,3,12,10,0,11,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37457 : Forces 15 137 15 [1,3,0,10,12,11,9,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37458 : Forces 15 137 15 [1,3,14,10,12,11,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a),(2,p 0xeae5a9254941c420c),(2,p 0x5d5294926420e)] ?_
  decide +kernel

theorem step37459 : Forces 15 137 15 [1,3,0,10,12,11,9,14,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step37460 : Forces 15 137 15 [1,3,0,10,12,11,9,0,6,14,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37461 : Forces 15 137 15 [1,3,0,10,12,11,9,0,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33062 : Forces 15 137 14 [1,3,0,10,12,11,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37459⟩, True.intro⟩, step37460⟩, step37461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25164 : Forces 15 137 13 [1,3,0,10,12,11,9,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33062
  decide +kernel

theorem step25165 : Forces 15 137 13 [1,3,0,10,0,11,9,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37462 : Forces 15 137 15 [1,3,0,10,0,11,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37463 : Forces 15 137 15 [1,3,14,10,0,11,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41574 : Forces 15 137 17 [1,3,0,10,14,11,9,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41575 : Forces 15 137 17 [1,3,16,10,14,11,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step41576 : Forces 15 137 17 [1,3,0,10,14,11,9,16,6,12,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step41577 : Forces 15 137 17 [1,3,0,10,14,11,9,0,6,12,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step39896 : Forces 15 137 16 [1,3,0,10,14,11,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41576⟩, True.intro⟩, True.intro⟩, step41577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37464 : Forces 15 137 15 [1,3,0,10,14,11,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39896
  decide +kernel

theorem step37465 : Forces 15 137 15 [1,3,0,10,0,11,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step37466 : Forces 15 137 15 [1,3,0,10,0,11,9,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33063 : Forces 15 137 14 [1,3,0,10,0,11,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37463⟩, True.intro⟩, step37464⟩, True.intro⟩, True.intro⟩, step37465⟩, True.intro⟩, True.intro⟩, step37466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25166 : Forces 15 137 13 [1,3,0,10,0,11,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33063
  decide +kernel

theorem step25167 : Forces 15 137 13 [1,3,0,10,0,11,9,0,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14120 : Forces 15 137 12 [1,3,0,10,0,11,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25163⟩, True.intro⟩, step25164⟩, True.intro⟩, True.intro⟩, step25165⟩, True.intro⟩, step25166⟩, step25167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25168 : Forces 15 137 13 [1,3,0,10,0,0,9,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step25169 : Forces 15 137 13 [1,3,12,10,0,0,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37467 : Forces 15 137 15 [1,3,0,10,12,0,9,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37468 : Forces 15 137 15 [1,3,14,10,12,0,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step37469 : Forces 15 137 15 [1,3,0,10,12,14,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step37470 : Forces 15 137 15 [1,3,0,10,12,0,9,11,6,14,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step37471 : Forces 15 137 15 [1,3,0,10,12,0,9,11,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33064 : Forces 15 137 14 [1,3,0,10,12,0,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37468⟩, True.intro⟩, True.intro⟩, step37469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37470⟩, step37471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25170 : Forces 15 137 13 [1,3,0,10,12,0,9,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33064
  decide +kernel

theorem step25171 : Forces 15 137 13 [1,3,0,10,0,12,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step25172 : Forces 15 137 13 [1,3,0,10,0,0,9,11,6,12,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0aa239482c518828c2),(1333,p 0xb5ac79629481c318818c2),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step25173 : Forces 15 137 13 [1,3,0,10,0,0,9,11,6,0,12,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step14121 : Forces 15 137 12 [1,3,0,10,0,0,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25169⟩, True.intro⟩, step25170⟩, step25171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25172⟩, step25173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25174 : Forces 15 137 13 [1,3,0,10,0,0,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25175 : Forces 15 137 13 [1,3,12,10,0,0,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25176 : Forces 15 137 13 [1,3,0,10,12,0,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d431692a520e4c731439882c518828c2),(1,p 0x10840631818c6),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step37472 : Forces 15 137 15 [1,3,0,10,0,12,9,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37473 : Forces 15 137 15 [1,3,14,10,0,12,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step41578 : Forces 15 137 17 [1,3,0,10,14,12,9,0,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41579 : Forces 15 137 17 [1,3,16,10,14,12,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step42526 : Forces 15 137 19 [1,3,0,10,14,12,9,16,6,11,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42527 : Forces 15 137 19 [1,3,18,10,14,12,9,16,6,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step42528 : Forces 15 137 19 [1,3,0,10,14,12,9,16,6,11,18,8,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step42373 : Forces 15 137 18 [1,3,0,10,14,12,9,16,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41580 : Forces 15 137 17 [1,3,0,10,14,12,9,16,6,11,0,8,5,2] [] Required := by
  refine advance 8 10 ?_ step42373
  decide +kernel

theorem step41581 : Forces 15 137 17 [1,3,0,10,14,12,9,0,6,11,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step39897 : Forces 15 137 16 [1,3,0,10,14,12,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41580⟩, True.intro⟩, True.intro⟩, step41581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37474 : Forces 15 137 15 [1,3,0,10,14,12,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39897
  decide +kernel

theorem step41582 : Forces 15 137 17 [1,3,0,10,0,12,9,14,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41583 : Forces 15 137 17 [1,3,16,10,0,12,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42529 : Forces 15 137 19 [1,3,0,10,16,12,9,14,6,11,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42530 : Forces 15 137 19 [1,3,18,10,16,12,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step42531 : Forces 15 137 19 [1,3,0,10,16,12,9,14,6,11,18,8,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step42374 : Forces 15 137 18 [1,3,0,10,16,12,9,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41584 : Forces 15 137 17 [1,3,0,10,16,12,9,14,6,11,0,8,5,2] [] Required := by
  refine advance 8 10 ?_ step42374
  decide +kernel

theorem step41585 : Forces 15 137 17 [1,3,0,10,0,12,9,14,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39898 : Forces 15 137 16 [1,3,0,10,0,12,9,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41583⟩, True.intro⟩, step41584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37475 : Forces 15 137 15 [1,3,0,10,0,12,9,14,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39898
  decide +kernel

theorem step37476 : Forces 15 137 15 [1,3,0,10,0,12,9,0,6,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33065 : Forces 15 137 14 [1,3,0,10,0,12,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37473⟩, True.intro⟩, step37474⟩, True.intro⟩, True.intro⟩, step37475⟩, True.intro⟩, True.intro⟩, step37476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25177 : Forces 15 137 13 [1,3,0,10,0,12,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33065
  decide +kernel

theorem step25178 : Forces 15 137 13 [1,3,0,10,0,0,9,12,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0aa239482c518828c2),(1333,p 0xb5ac79629481c318818c2),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step25179 : Forces 15 137 13 [1,3,0,10,0,0,9,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14122 : Forces 15 137 12 [1,3,0,10,0,0,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25175⟩, True.intro⟩, step25176⟩, step25177⟩, True.intro⟩, step25178⟩, True.intro⟩, True.intro⟩, step25179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14123 : Forces 15 137 12 [1,3,0,10,0,0,9,0,6,0,11,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72925ca41c99e39482c518828c2),(4,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step6100 : Forces 15 137 11 [1,3,0,10,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14118⟩, True.intro⟩, step14119⟩, step14120⟩, True.intro⟩, step14121⟩, True.intro⟩, step14122⟩, step14123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14124 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14125 : Forces 15 137 12 [1,3,11,0,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25180 : Forces 15 137 13 [1,3,0,11,10,0,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25181 : Forces 15 137 13 [1,3,12,11,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25182 : Forces 15 137 13 [1,3,0,11,10,12,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step25183 : Forces 15 137 13 [1,3,0,11,10,0,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37477 : Forces 15 137 15 [1,3,0,11,10,0,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37478 : Forces 15 137 15 [1,3,14,11,10,0,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41586 : Forces 15 137 17 [1,3,0,11,10,14,9,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41587 : Forces 15 137 17 [1,3,16,11,10,14,9,0,6,12,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x74e5a862d254a41c4a0c),(1667,p 0xb5ac4a10)] ?_
  decide +kernel

theorem step42375 : Forces 15 137 18 [1,3,0,11,10,14,9,16,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42376 : Forces 15 137 18 [1,3,17,11,10,14,9,16,6,12,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step42377 : Forces 15 137 18 [1,3,0,11,10,14,9,16,6,12,17,8,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step41588 : Forces 15 137 17 [1,3,0,11,10,14,9,16,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41589 : Forces 15 137 17 [1,3,0,11,10,14,9,0,6,12,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step39899 : Forces 15 137 16 [1,3,0,11,10,14,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41588⟩, True.intro⟩, True.intro⟩, step41589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37479 : Forces 15 137 15 [1,3,0,11,10,14,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39899
  decide +kernel

theorem step41590 : Forces 15 137 17 [1,3,0,11,10,0,9,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41591 : Forces 15 137 17 [1,3,16,11,10,0,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42378 : Forces 15 137 18 [1,3,0,11,10,16,9,14,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42379 : Forces 15 137 18 [1,3,17,11,10,16,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step42380 : Forces 15 137 18 [1,3,0,11,10,16,9,14,6,12,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step41592 : Forces 15 137 17 [1,3,0,11,10,16,9,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41593 : Forces 15 137 17 [1,3,0,11,10,0,9,14,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step39900 : Forces 15 137 16 [1,3,0,11,10,0,9,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41591⟩, True.intro⟩, True.intro⟩, step41592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37480 : Forces 15 137 15 [1,3,0,11,10,0,9,14,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39900
  decide +kernel

theorem step37481 : Forces 15 137 15 [1,3,0,11,10,0,9,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step33066 : Forces 15 137 14 [1,3,0,11,10,0,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37478⟩, True.intro⟩, True.intro⟩, step37479⟩, True.intro⟩, step37480⟩, True.intro⟩, True.intro⟩, step37481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25184 : Forces 15 137 13 [1,3,0,11,10,0,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33066
  decide +kernel

theorem step25185 : Forces 15 137 13 [1,3,0,11,10,0,9,0,6,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d39492e520e4c9314398834518828c2),(1,p 0x172949264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step14126 : Forces 15 137 12 [1,3,0,11,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25181⟩, True.intro⟩, True.intro⟩, step25182⟩, True.intro⟩, step25183⟩, True.intro⟩, step25184⟩, step25185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25186 : Forces 15 137 13 [1,3,0,0,10,11,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step25187 : Forces 15 137 13 [1,3,12,0,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37482 : Forces 15 137 15 [1,3,0,12,10,11,9,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37483 : Forces 15 137 15 [1,3,14,12,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step37484 : Forces 15 137 15 [1,3,0,12,10,11,9,14,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step37485 : Forces 15 137 15 [1,3,0,12,10,11,9,0,6,14,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37486 : Forces 15 137 15 [1,3,0,12,10,11,9,0,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33067 : Forces 15 137 14 [1,3,0,12,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37484⟩, True.intro⟩, step37485⟩, step37486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25188 : Forces 15 137 13 [1,3,0,12,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33067
  decide +kernel

theorem step25189 : Forces 15 137 13 [1,3,0,0,10,11,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step25190 : Forces 15 137 13 [1,3,0,0,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25191 : Forces 15 137 13 [1,3,0,0,10,11,9,0,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14127 : Forces 15 137 12 [1,3,0,0,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25187⟩, step25188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25189⟩, True.intro⟩, step25190⟩, step25191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14128 : Forces 15 137 12 [1,3,0,0,10,0,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x75d394916a40a51c990628f2c518828c2),(1905,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step25192 : Forces 15 137 13 [1,3,0,0,10,0,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25193 : Forces 15 137 13 [1,3,12,0,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37487 : Forces 15 137 15 [1,3,0,12,10,0,9,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37488 : Forces 15 137 15 [1,3,14,12,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step41594 : Forces 15 137 17 [1,3,0,12,10,14,9,0,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41595 : Forces 15 137 17 [1,3,16,12,10,14,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x74e5a862d254a41c4a0c),(1667,p 0xb5ac4a10)] ?_
  decide +kernel

theorem step41596 : Forces 15 137 17 [1,3,0,12,10,14,9,16,6,11,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step41597 : Forces 15 137 17 [1,3,0,12,10,14,9,0,6,11,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step39901 : Forces 15 137 16 [1,3,0,12,10,14,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41596⟩, True.intro⟩, True.intro⟩, step41597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37489 : Forces 15 137 15 [1,3,0,12,10,14,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39901
  decide +kernel

theorem step41598 : Forces 15 137 17 [1,3,0,12,10,0,9,14,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41599 : Forces 15 137 17 [1,3,16,12,10,0,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step42532 : Forces 15 137 19 [1,3,0,12,10,16,9,14,6,11,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42533 : Forces 15 137 19 [1,3,18,12,10,16,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 2 5 6 10 40 ?_
  decide +kernel

theorem step42534 : Forces 15 137 19 [1,3,0,12,10,16,9,14,6,11,18,8,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step42381 : Forces 15 137 18 [1,3,0,12,10,16,9,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41600 : Forces 15 137 17 [1,3,0,12,10,16,9,14,6,11,0,8,5,2] [] Required := by
  refine advance 8 10 ?_ step42381
  decide +kernel

theorem step41601 : Forces 15 137 17 [1,3,0,12,10,0,9,14,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39902 : Forces 15 137 16 [1,3,0,12,10,0,9,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41599⟩, True.intro⟩, True.intro⟩, step41600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37490 : Forces 15 137 15 [1,3,0,12,10,0,9,14,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39902
  decide +kernel

theorem step37491 : Forces 15 137 15 [1,3,0,12,10,0,9,0,6,11,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33068 : Forces 15 137 14 [1,3,0,12,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37488⟩, True.intro⟩, True.intro⟩, step37489⟩, True.intro⟩, step37490⟩, True.intro⟩, True.intro⟩, step37491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25194 : Forces 15 137 13 [1,3,0,12,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33068
  decide +kernel

theorem step25195 : Forces 15 137 13 [1,3,0,0,10,12,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25196 : Forces 15 137 13 [1,3,0,0,10,0,9,12,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step25197 : Forces 15 137 13 [1,3,0,0,10,0,9,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14129 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25193⟩, step25194⟩, True.intro⟩, step25195⟩, True.intro⟩, step25196⟩, True.intro⟩, True.intro⟩, step25197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14130 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,0,11,8,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step6101 : Forces 15 137 11 [1,3,0,0,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14125⟩, step14126⟩, True.intro⟩, step14127⟩, True.intro⟩, step14128⟩, True.intro⟩, step14129⟩, step14130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14131 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step14132 : Forces 15 137 12 [1,3,11,0,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25198 : Forces 15 137 13 [1,3,0,11,0,10,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25199 : Forces 15 137 13 [1,3,12,11,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37492 : Forces 15 137 15 [1,3,0,11,12,10,9,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37493 : Forces 15 137 15 [1,3,14,11,12,10,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0xeae5a9254941c420c),(953,p 0x7572949264a0e),(476,p 0x5d5294926420e),(1905,p 0x1754a5244210)] ?_
  decide +kernel

theorem step37494 : Forces 15 137 15 [1,3,0,11,12,10,9,14,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step41602 : Forces 15 137 17 [1,3,0,11,12,10,9,0,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41603 : Forces 15 137 17 [1,3,16,11,12,10,9,0,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41604 : Forces 15 137 17 [1,3,0,11,12,10,9,16,6,14,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step41605 : Forces 15 137 17 [1,3,0,11,12,10,9,0,6,14,16,8,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step39903 : Forces 15 137 16 [1,3,0,11,12,10,9,0,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41604⟩, True.intro⟩, True.intro⟩, step41605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37495 : Forces 15 137 15 [1,3,0,11,12,10,9,0,6,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39903
  decide +kernel

theorem step37496 : Forces 15 137 15 [1,3,0,11,12,10,9,0,6,0,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33069 : Forces 15 137 14 [1,3,0,11,12,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37494⟩, True.intro⟩, step37495⟩, step37496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25200 : Forces 15 137 13 [1,3,0,11,12,10,9,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33069
  decide +kernel

theorem step25201 : Forces 15 137 13 [1,3,0,11,0,10,9,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37497 : Forces 15 137 15 [1,3,0,11,0,10,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37498 : Forces 15 137 15 [1,3,14,11,0,10,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41606 : Forces 15 137 17 [1,3,0,11,14,10,9,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41607 : Forces 15 137 17 [1,3,16,11,14,10,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step41608 : Forces 15 137 17 [1,3,0,11,14,10,9,16,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41609 : Forces 15 137 17 [1,3,0,11,14,10,9,0,6,12,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step39904 : Forces 15 137 16 [1,3,0,11,14,10,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41608⟩, True.intro⟩, True.intro⟩, step41609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37499 : Forces 15 137 15 [1,3,0,11,14,10,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39904
  decide +kernel

theorem step37500 : Forces 15 137 15 [1,3,0,11,0,10,9,14,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step37501 : Forces 15 137 15 [1,3,0,11,0,10,9,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33070 : Forces 15 137 14 [1,3,0,11,0,10,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37498⟩, True.intro⟩, step37499⟩, True.intro⟩, True.intro⟩, step37500⟩, True.intro⟩, True.intro⟩, step37501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25202 : Forces 15 137 13 [1,3,0,11,0,10,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33070
  decide +kernel

theorem step25203 : Forces 15 137 13 [1,3,0,11,0,10,9,0,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14133 : Forces 15 137 12 [1,3,0,11,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25199⟩, True.intro⟩, step25200⟩, True.intro⟩, True.intro⟩, step25201⟩, True.intro⟩, step25202⟩, step25203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25204 : Forces 15 137 13 [1,3,0,0,11,10,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step25205 : Forces 15 137 13 [1,3,12,0,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37502 : Forces 15 137 15 [1,3,0,12,11,10,9,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37503 : Forces 15 137 15 [1,3,14,12,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step37504 : Forces 15 137 15 [1,3,0,12,11,10,9,14,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step41610 : Forces 15 137 17 [1,3,0,12,11,10,9,0,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41611 : Forces 15 137 17 [1,3,16,12,11,10,9,0,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41612 : Forces 15 137 17 [1,3,0,12,11,10,9,16,6,14,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a45ad034618830c2),(370,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step41613 : Forces 15 137 17 [1,3,0,12,11,10,9,0,6,14,16,8,5,2] [] Required := by
  refine collision 4 7 9 11 30 ?_
  decide +kernel

theorem step39905 : Forces 15 137 16 [1,3,0,12,11,10,9,0,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41612⟩, True.intro⟩, True.intro⟩, step41613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37505 : Forces 15 137 15 [1,3,0,12,11,10,9,0,6,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39905
  decide +kernel

theorem step41614 : Forces 15 137 17 [1,3,0,12,11,10,9,0,6,0,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74c524b948389418420a34518828c2),(2,p 0x2e5a9254941c420c24418820c2),(2,p 0x15294926420e1c318818c2)] ?_
  decide +kernel

theorem step41615 : Forces 15 137 17 [1,3,16,12,11,10,9,0,6,0,14,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step41616 : Forces 15 137 17 [1,3,0,12,11,10,9,16,6,0,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step41617 : Forces 15 137 17 [1,3,0,12,11,10,9,0,6,16,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step39906 : Forces 15 137 16 [1,3,0,12,11,10,9,0,6,0,14,8,5,2] [] Required := by
  refine splitGap ?_ step41614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41616⟩, True.intro⟩, step41617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37506 : Forces 15 137 15 [1,3,0,12,11,10,9,0,6,0,14,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39906
  decide +kernel

theorem step33071 : Forces 15 137 14 [1,3,0,12,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37504⟩, True.intro⟩, step37505⟩, step37506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25206 : Forces 15 137 13 [1,3,0,12,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33071
  decide +kernel

theorem step25207 : Forces 15 137 13 [1,3,0,0,11,10,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step25208 : Forces 15 137 13 [1,3,0,0,11,10,9,0,6,12,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25209 : Forces 15 137 13 [1,3,0,0,11,10,9,0,6,0,12,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d39492e520e250612828f34618830c2),(238,p 0x5cb524992838d24418820c2),(953,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step14134 : Forces 15 137 12 [1,3,0,0,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25205⟩, step25206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25207⟩, True.intro⟩, step25208⟩, step25209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14135 : Forces 15 137 12 [1,3,0,0,0,10,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(294,p 0x3ac96a48a520528e44d24418820c2),(882,p 0x1d5cb52452903cd24418820c2),(295,p 0x1d5ca52452903cd24318818c2),(588,p 0x1954a524529034b1c318818c2),(588,p 0x294a162108)] ?_
  decide +kernel

theorem step25210 : Forces 15 137 13 [1,3,0,0,0,10,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step25211 : Forces 15 137 13 [1,3,12,0,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37507 : Forces 15 137 15 [1,3,0,12,0,10,9,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37508 : Forces 15 137 15 [1,3,14,12,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step41618 : Forces 15 137 17 [1,3,0,12,14,10,9,0,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41619 : Forces 15 137 17 [1,3,16,12,14,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step41620 : Forces 15 137 17 [1,3,0,12,14,10,9,16,6,11,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step41621 : Forces 15 137 17 [1,3,0,12,14,10,9,0,6,11,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step39907 : Forces 15 137 16 [1,3,0,12,14,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41620⟩, True.intro⟩, True.intro⟩, step41621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37509 : Forces 15 137 15 [1,3,0,12,14,10,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39907
  decide +kernel

theorem step37510 : Forces 15 137 15 [1,3,0,12,0,10,9,14,6,11,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step37511 : Forces 15 137 15 [1,3,0,12,0,10,9,0,6,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33072 : Forces 15 137 14 [1,3,0,12,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37508⟩, True.intro⟩, step37509⟩, True.intro⟩, True.intro⟩, step37510⟩, True.intro⟩, True.intro⟩, step37511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25212 : Forces 15 137 13 [1,3,0,12,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33072
  decide +kernel

theorem step25213 : Forces 15 137 13 [1,3,0,0,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25214 : Forces 15 137 13 [1,3,0,0,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step25215 : Forces 15 137 13 [1,3,0,0,0,10,9,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step14136 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25211⟩, step25212⟩, step25213⟩, True.intro⟩, True.intro⟩, step25214⟩, True.intro⟩, True.intro⟩, step25215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14137 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step6102 : Forces 15 137 11 [1,3,0,0,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14132⟩, step14133⟩, step14134⟩, True.intro⟩, True.intro⟩, step14135⟩, True.intro⟩, step14136⟩, step14137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6103 : Forces 15 137 11 [1,3,0,0,0,0,9,10,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0xeba72922d4814a3934cf2c518828c2),(196,p 0xeb25a92294814a3933cd24418820c2),(1177,p 0x32a94a48f34b1c318818c2),(588,p 0x32a94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step6104 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0xe9cb50e5a4b94839544f34518828c2),(371,p 0xe9cb50e5a4b94839344f2c518828c2),(370,p 0x2d6b10840f2c91c318818c2),(1852,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step6105 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,0,10,8,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2567 : Forces 15 137 10 [1,3,0,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step6098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6099⟩, step6100⟩, step6101⟩, step6102⟩, True.intro⟩, step6103⟩, True.intro⟩, step6104⟩, step6105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2568 : Forces 15 137 10 [1,3,0,0,0,0,0,9,6,0,0,8,5,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step2569 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,9,0,8,5,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step2570 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,0,9,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0xe9ca4975534cf2c518828c2),(967,p 0xb96a4954d13cd24418820c2),(323,p 0xb94a4933cf34b24318818c2)] ?_
  decide +kernel

theorem step1509 : Forces 15 137 9 [1,3,0,0,0,0,0,0,0,6,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0xeba72d465755344f34518828c2),(2,p 0xeba5ad45d54d13cd24418820c2),(2,p 0x3a5ad655344f3491c318818c2)] ?_
  decide +kernel

theorem step1510 : Forces 15 137 9 [1,3,8,0,0,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b2689e6962108)] ?_
  decide +kernel

theorem step2571 : Forces 15 137 10 [1,3,0,8,0,0,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa9a2394834518828c2),(2,p 0x75d2d6a2eaa689e314824418820c2),(2,p 0x74b5acaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step2572 : Forces 15 137 10 [1,3,9,8,0,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(98,p 0x3ae9cb51d5d75531ca40e51862883142),(20,p 0x3ae9cb51d5d54d31ca40e51862883142),(98,p 0x3ae9cb51b5d54d31ca40e51862883142),(19,p 0x3ae9cb51b5d54d118a40c51862883142),(196,p 0x3ae9cb5175d54d118a40c51852882942),(157,p 0x3ae9cb5175554d118a40c51852882942),(373,p 0xeba5ad45d54d13c52902946),(215,p 0x1d64b5a8aa689e314a),(275,p 0x1d5cb5a8aa689e314a),(39,p 0x6cb5ac9a279a294a),(118,p 0x64b5ac9a279a294a)] ?_
  decide +kernel

theorem step2573 : Forces 15 137 10 [1,3,0,8,9,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3ae9cb5195d54c8314398834518828c2),(434,p 0x74b5acaa689e318a1c318818c2)] ?_
  decide +kernel

end Pure15L137
