import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94357 : Forces 13 101 10 [3,1,0,5,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step94358 : Forces 13 101 10 [3,1,9,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step158570 : Forces 13 101 11 [3,1,0,5,9,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158571 : Forces 13 101 11 [3,1,10,5,9,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step242139 : Forces 13 101 12 [3,1,0,5,9,10,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step242140 : Forces 13 101 12 [3,1,11,5,9,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step337708 : Forces 13 101 13 [3,1,0,5,9,10,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337709 : Forces 13 101 13 [3,1,12,5,9,10,7,11,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step397768 : Forces 13 101 14 [3,1,0,5,9,10,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397769 : Forces 13 101 14 [3,1,13,5,9,10,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step397770 : Forces 13 101 14 [3,1,0,5,9,10,7,11,12,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step337710 : Forces 13 101 13 [3,1,0,5,9,10,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step397768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337711 : Forces 13 101 13 [3,1,0,5,9,10,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242141 : Forces 13 101 12 [3,1,0,5,9,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step337708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337710⟩, step337711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337712 : Forces 13 101 13 [3,1,0,5,9,10,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337713 : Forces 13 101 13 [3,1,12,5,9,10,7,0,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step337714 : Forces 13 101 13 [3,1,0,5,9,10,7,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step337715 : Forces 13 101 13 [3,1,0,5,9,10,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step242142 : Forces 13 101 12 [3,1,0,5,9,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step337712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337714⟩, True.intro⟩, step337715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242143 : Forces 13 101 12 [3,1,0,5,9,10,7,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step158572 : Forces 13 101 11 [3,1,0,5,9,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step242139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242141⟩, step242142⟩, step242143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242144 : Forces 13 101 12 [3,1,0,5,9,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242145 : Forces 13 101 12 [3,1,11,5,9,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step337716 : Forces 13 101 13 [3,1,0,5,9,11,7,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337717 : Forces 13 101 13 [3,1,12,5,9,11,7,10,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step397771 : Forces 13 101 14 [3,1,0,5,9,11,7,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397772 : Forces 13 101 14 [3,1,13,5,9,11,7,10,12,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step397773 : Forces 13 101 14 [3,1,0,5,9,11,7,10,12,13,6,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step337718 : Forces 13 101 13 [3,1,0,5,9,11,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step397771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337719 : Forces 13 101 13 [3,1,0,5,9,11,7,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242146 : Forces 13 101 12 [3,1,0,5,9,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step337716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337718⟩, step337719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337720 : Forces 13 101 13 [3,1,0,5,9,0,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337721 : Forces 13 101 13 [3,1,12,5,9,0,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337722 : Forces 13 101 13 [3,1,0,5,9,12,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step397774 : Forces 13 101 14 [3,1,0,5,9,0,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step397775 : Forces 13 101 14 [3,1,13,5,9,0,7,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step397776 : Forces 13 101 14 [3,1,0,5,9,13,7,10,11,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step337723 : Forces 13 101 13 [3,1,0,5,9,0,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step397774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397775⟩, True.intro⟩, True.intro⟩, step397776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242147 : Forces 13 101 12 [3,1,0,5,9,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step337720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337721⟩, True.intro⟩, True.intro⟩, step337722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242148 : Forces 13 101 12 [3,1,0,5,9,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158573 : Forces 13 101 11 [3,1,0,5,9,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242145⟩, True.intro⟩, True.intro⟩, step242146⟩, True.intro⟩, True.intro⟩, step242147⟩, step242148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242149 : Forces 13 101 12 [3,1,0,5,9,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242150 : Forces 13 101 12 [3,1,11,5,9,0,7,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step337724 : Forces 13 101 13 [3,1,0,5,9,11,7,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337725 : Forces 13 101 13 [3,1,12,5,9,11,7,0,10,0,6,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step397777 : Forces 13 101 14 [3,1,0,5,9,11,7,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397778 : Forces 13 101 14 [3,1,13,5,9,11,7,12,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step397779 : Forces 13 101 14 [3,1,0,5,9,11,7,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step337726 : Forces 13 101 13 [3,1,0,5,9,11,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step397777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337727 : Forces 13 101 13 [3,1,0,5,9,11,7,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242151 : Forces 13 101 12 [3,1,0,5,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step337724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337726⟩, True.intro⟩, step337727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337728 : Forces 13 101 13 [3,1,0,5,9,0,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337729 : Forces 13 101 13 [3,1,12,5,9,0,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337730 : Forces 13 101 13 [3,1,0,5,9,12,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step337731 : Forces 13 101 13 [3,1,0,5,9,0,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242152 : Forces 13 101 12 [3,1,0,5,9,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step337728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337729⟩, True.intro⟩, True.intro⟩, step337730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337732 : Forces 13 101 13 [3,1,0,5,9,0,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337733 : Forces 13 101 13 [3,1,12,5,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337734 : Forces 13 101 13 [3,1,0,5,9,12,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step337735 : Forces 13 101 13 [3,1,0,5,9,0,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242153 : Forces 13 101 12 [3,1,0,5,9,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step337732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337733⟩, True.intro⟩, True.intro⟩, step337734⟩, True.intro⟩, step337735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158574 : Forces 13 101 11 [3,1,0,5,9,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242150⟩, True.intro⟩, True.intro⟩, step242151⟩, True.intro⟩, step242152⟩, True.intro⟩, step242153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242154 : Forces 13 101 12 [3,1,0,5,9,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242155 : Forces 13 101 12 [3,1,11,5,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242156 : Forces 13 101 12 [3,1,0,5,9,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step242157 : Forces 13 101 12 [3,1,0,5,9,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step337736 : Forces 13 101 13 [3,1,0,5,9,0,7,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337737 : Forces 13 101 13 [3,1,12,5,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step337738 : Forces 13 101 13 [3,1,0,5,9,12,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step397780 : Forces 13 101 14 [3,1,0,5,9,0,7,12,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step397781 : Forces 13 101 14 [3,1,13,5,9,0,7,12,11,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step397782 : Forces 13 101 14 [3,1,0,5,9,13,7,12,11,10,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step337739 : Forces 13 101 13 [3,1,0,5,9,0,7,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step397780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397781⟩, True.intro⟩, True.intro⟩, step397782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242158 : Forces 13 101 12 [3,1,0,5,9,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step337736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337737⟩, True.intro⟩, True.intro⟩, step337738⟩, True.intro⟩, step337739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158575 : Forces 13 101 11 [3,1,0,5,9,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step242154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242155⟩, True.intro⟩, True.intro⟩, step242156⟩, True.intro⟩, step242157⟩, step242158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94359 : Forces 13 101 10 [3,1,0,5,9,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step158570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158571⟩, True.intro⟩, True.intro⟩, step158572⟩, True.intro⟩, step158573⟩, step158574⟩, step158575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158576 : Forces 13 101 11 [3,1,0,5,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158577 : Forces 13 101 11 [3,1,10,5,0,9,7,0,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step242159 : Forces 13 101 12 [3,1,0,5,10,9,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step242160 : Forces 13 101 12 [3,1,11,5,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step337740 : Forces 13 101 13 [3,1,0,5,10,9,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337741 : Forces 13 101 13 [3,1,12,5,10,9,7,11,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step397783 : Forces 13 101 14 [3,1,0,5,10,9,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397784 : Forces 13 101 14 [3,1,13,5,10,9,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step397785 : Forces 13 101 14 [3,1,0,5,10,9,7,11,12,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step337742 : Forces 13 101 13 [3,1,0,5,10,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step397783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337743 : Forces 13 101 13 [3,1,0,5,10,9,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242161 : Forces 13 101 12 [3,1,0,5,10,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step337740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337742⟩, step337743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337744 : Forces 13 101 13 [3,1,0,5,10,9,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337745 : Forces 13 101 13 [3,1,12,5,10,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step337746 : Forces 13 101 13 [3,1,0,5,10,9,7,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step337747 : Forces 13 101 13 [3,1,0,5,10,9,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step242162 : Forces 13 101 12 [3,1,0,5,10,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step337744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337746⟩, True.intro⟩, step337747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242163 : Forces 13 101 12 [3,1,0,5,10,9,7,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step158578 : Forces 13 101 11 [3,1,0,5,10,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step242159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242161⟩, step242162⟩, step242163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242164 : Forces 13 101 12 [3,1,0,5,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step242165 : Forces 13 101 12 [3,1,11,5,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step242166 : Forces 13 101 12 [3,1,0,5,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337748 : Forces 13 101 13 [3,1,0,5,0,9,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337749 : Forces 13 101 13 [3,1,12,5,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337750 : Forces 13 101 13 [3,1,0,5,12,9,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step397786 : Forces 13 101 14 [3,1,0,5,0,9,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397787 : Forces 13 101 14 [3,1,13,5,0,9,7,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step397788 : Forces 13 101 14 [3,1,0,5,13,9,7,10,11,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step337751 : Forces 13 101 13 [3,1,0,5,0,9,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step397786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397787⟩, True.intro⟩, step397788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242167 : Forces 13 101 12 [3,1,0,5,0,9,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step337748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337749⟩, True.intro⟩, step337750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242168 : Forces 13 101 12 [3,1,0,5,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158579 : Forces 13 101 11 [3,1,0,5,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242165⟩, True.intro⟩, step242166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242167⟩, step242168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242169 : Forces 13 101 12 [3,1,0,5,0,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step242170 : Forces 13 101 12 [3,1,11,5,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step242171 : Forces 13 101 12 [3,1,0,5,11,9,7,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337752 : Forces 13 101 13 [3,1,0,5,0,9,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337753 : Forces 13 101 13 [3,1,12,5,0,9,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337754 : Forces 13 101 13 [3,1,0,5,12,9,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step337755 : Forces 13 101 13 [3,1,0,5,0,9,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242172 : Forces 13 101 12 [3,1,0,5,0,9,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step337752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337753⟩, True.intro⟩, step337754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337756 : Forces 13 101 13 [3,1,0,5,0,9,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337757 : Forces 13 101 13 [3,1,12,5,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337758 : Forces 13 101 13 [3,1,0,5,12,9,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step337759 : Forces 13 101 13 [3,1,0,5,0,9,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242173 : Forces 13 101 12 [3,1,0,5,0,9,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step337756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337757⟩, True.intro⟩, step337758⟩, True.intro⟩, True.intro⟩, step337759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158580 : Forces 13 101 11 [3,1,0,5,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242170⟩, True.intro⟩, step242171⟩, True.intro⟩, True.intro⟩, step242172⟩, True.intro⟩, step242173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158581 : Forces 13 101 11 [3,1,0,5,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step94360 : Forces 13 101 10 [3,1,0,5,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step158576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158577⟩, True.intro⟩, step158578⟩, True.intro⟩, True.intro⟩, step158579⟩, step158580⟩, step158581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158582 : Forces 13 101 11 [3,1,0,5,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158583 : Forces 13 101 11 [3,1,10,5,0,0,7,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step242174 : Forces 13 101 12 [3,1,0,5,10,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242175 : Forces 13 101 12 [3,1,11,5,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step337760 : Forces 13 101 13 [3,1,0,5,10,11,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337761 : Forces 13 101 13 [3,1,12,5,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step337762 : Forces 13 101 13 [3,1,0,5,10,11,7,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step337763 : Forces 13 101 13 [3,1,0,5,10,11,7,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242176 : Forces 13 101 12 [3,1,0,5,10,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step337760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337762⟩, step337763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337764 : Forces 13 101 13 [3,1,0,5,10,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337765 : Forces 13 101 13 [3,1,12,5,10,0,7,9,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step337766 : Forces 13 101 13 [3,1,0,5,10,12,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337767 : Forces 13 101 13 [3,1,0,5,10,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242177 : Forces 13 101 12 [3,1,0,5,10,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step337764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337765⟩, True.intro⟩, True.intro⟩, step337766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337768 : Forces 13 101 13 [3,1,0,5,10,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337769 : Forces 13 101 13 [3,1,12,5,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337770 : Forces 13 101 13 [3,1,0,5,10,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step397789 : Forces 13 101 14 [3,1,0,5,10,0,7,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step397790 : Forces 13 101 14 [3,1,13,5,10,0,7,9,12,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397791 : Forces 13 101 14 [3,1,0,5,10,13,7,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step337771 : Forces 13 101 13 [3,1,0,5,10,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step397789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397790⟩, True.intro⟩, True.intro⟩, step397791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242178 : Forces 13 101 12 [3,1,0,5,10,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step337768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337769⟩, True.intro⟩, True.intro⟩, step337770⟩, True.intro⟩, True.intro⟩, step337771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158584 : Forces 13 101 11 [3,1,0,5,10,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242175⟩, True.intro⟩, True.intro⟩, step242176⟩, True.intro⟩, True.intro⟩, step242177⟩, step242178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242179 : Forces 13 101 12 [3,1,0,5,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step242180 : Forces 13 101 12 [3,1,11,5,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step242181 : Forces 13 101 12 [3,1,0,5,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337772 : Forces 13 101 13 [3,1,0,5,0,10,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337773 : Forces 13 101 13 [3,1,12,5,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step337774 : Forces 13 101 13 [3,1,0,5,12,10,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337775 : Forces 13 101 13 [3,1,0,5,0,10,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242182 : Forces 13 101 12 [3,1,0,5,0,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step337772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337773⟩, True.intro⟩, step337774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242183 : Forces 13 101 12 [3,1,0,5,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158585 : Forces 13 101 11 [3,1,0,5,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242180⟩, True.intro⟩, step242181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242182⟩, step242183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242184 : Forces 13 101 12 [3,1,0,5,0,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step242185 : Forces 13 101 12 [3,1,11,5,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step242186 : Forces 13 101 12 [3,1,0,5,11,0,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337776 : Forces 13 101 13 [3,1,0,5,0,11,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337777 : Forces 13 101 13 [3,1,12,5,0,11,7,9,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397792 : Forces 13 101 14 [3,1,0,5,12,11,7,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397793 : Forces 13 101 14 [3,1,13,5,12,11,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397794 : Forces 13 101 14 [3,1,0,5,12,11,7,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step337778 : Forces 13 101 13 [3,1,0,5,12,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step397792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337779 : Forces 13 101 13 [3,1,0,5,0,11,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242187 : Forces 13 101 12 [3,1,0,5,0,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step337776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337777⟩, True.intro⟩, step337778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242188 : Forces 13 101 12 [3,1,0,5,0,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158586 : Forces 13 101 11 [3,1,0,5,0,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step242184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242185⟩, True.intro⟩, step242186⟩, step242187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158587 : Forces 13 101 11 [3,1,0,5,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step94361 : Forces 13 101 10 [3,1,0,5,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step158582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158583⟩, True.intro⟩, step158584⟩, step158585⟩, True.intro⟩, True.intro⟩, step158586⟩, step158587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158588 : Forces 13 101 11 [3,1,0,5,0,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158589 : Forces 13 101 11 [3,1,10,5,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step242189 : Forces 13 101 12 [3,1,0,5,10,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242190 : Forces 13 101 12 [3,1,11,5,10,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337780 : Forces 13 101 13 [3,1,0,5,10,11,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337781 : Forces 13 101 13 [3,1,12,5,10,11,7,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step337782 : Forces 13 101 13 [3,1,0,5,10,11,7,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step337783 : Forces 13 101 13 [3,1,0,5,10,11,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242191 : Forces 13 101 12 [3,1,0,5,10,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step337780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337782⟩, True.intro⟩, step337783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337784 : Forces 13 101 13 [3,1,0,5,10,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337785 : Forces 13 101 13 [3,1,12,5,10,0,7,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step337786 : Forces 13 101 13 [3,1,0,5,10,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337787 : Forces 13 101 13 [3,1,0,5,10,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242192 : Forces 13 101 12 [3,1,0,5,10,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step337784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337785⟩, True.intro⟩, True.intro⟩, step337786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337788 : Forces 13 101 13 [3,1,0,5,10,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337789 : Forces 13 101 13 [3,1,12,5,10,0,7,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337790 : Forces 13 101 13 [3,1,0,5,10,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step337791 : Forces 13 101 13 [3,1,0,5,10,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242193 : Forces 13 101 12 [3,1,0,5,10,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step337788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337789⟩, True.intro⟩, True.intro⟩, step337790⟩, True.intro⟩, step337791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158590 : Forces 13 101 11 [3,1,0,5,10,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242190⟩, True.intro⟩, True.intro⟩, step242191⟩, True.intro⟩, step242192⟩, True.intro⟩, step242193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242194 : Forces 13 101 12 [3,1,0,5,0,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step242195 : Forces 13 101 12 [3,1,11,5,0,10,7,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step337792 : Forces 13 101 13 [3,1,0,5,11,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337793 : Forces 13 101 13 [3,1,12,5,11,10,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step337794 : Forces 13 101 13 [3,1,0,5,11,10,7,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step337795 : Forces 13 101 13 [3,1,0,5,11,10,7,0,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step242196 : Forces 13 101 12 [3,1,0,5,11,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step337792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337794⟩, True.intro⟩, step337795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337796 : Forces 13 101 13 [3,1,0,5,0,10,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337797 : Forces 13 101 13 [3,1,12,5,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step337798 : Forces 13 101 13 [3,1,0,5,12,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337799 : Forces 13 101 13 [3,1,0,5,0,10,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242197 : Forces 13 101 12 [3,1,0,5,0,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step337796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337797⟩, True.intro⟩, step337798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242198 : Forces 13 101 12 [3,1,0,5,0,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158591 : Forces 13 101 11 [3,1,0,5,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242195⟩, True.intro⟩, step242196⟩, True.intro⟩, True.intro⟩, step242197⟩, True.intro⟩, step242198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242199 : Forces 13 101 12 [3,1,0,5,0,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step242200 : Forces 13 101 12 [3,1,11,5,0,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step337800 : Forces 13 101 13 [3,1,0,5,11,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337801 : Forces 13 101 13 [3,1,12,5,11,0,7,10,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337802 : Forces 13 101 13 [3,1,0,5,11,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step397795 : Forces 13 101 14 [3,1,0,5,11,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step397796 : Forces 13 101 14 [3,1,13,5,11,0,7,10,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step397797 : Forces 13 101 14 [3,1,0,5,11,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step337803 : Forces 13 101 13 [3,1,0,5,11,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step397795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397796⟩, True.intro⟩, True.intro⟩, step397797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242201 : Forces 13 101 12 [3,1,0,5,11,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step337800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337801⟩, True.intro⟩, True.intro⟩, step337802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337804 : Forces 13 101 13 [3,1,0,5,0,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337805 : Forces 13 101 13 [3,1,12,5,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337806 : Forces 13 101 13 [3,1,0,5,12,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337807 : Forces 13 101 13 [3,1,0,5,0,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242202 : Forces 13 101 12 [3,1,0,5,0,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step337804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337805⟩, True.intro⟩, step337806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242203 : Forces 13 101 12 [3,1,0,5,0,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158592 : Forces 13 101 11 [3,1,0,5,0,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step242199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242200⟩, True.intro⟩, step242201⟩, step242202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242204 : Forces 13 101 12 [3,1,0,5,0,0,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step242205 : Forces 13 101 12 [3,1,11,5,0,0,7,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242206 : Forces 13 101 12 [3,1,0,5,11,0,7,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step242207 : Forces 13 101 12 [3,1,0,5,0,11,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step242208 : Forces 13 101 12 [3,1,0,5,0,0,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step158593 : Forces 13 101 11 [3,1,0,5,0,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step242204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242205⟩, True.intro⟩, step242206⟩, step242207⟩, True.intro⟩, step242208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94362 : Forces 13 101 10 [3,1,0,5,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step158588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158589⟩, True.intro⟩, step158590⟩, step158591⟩, True.intro⟩, step158592⟩, True.intro⟩, step158593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158594 : Forces 13 101 11 [3,1,0,5,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158595 : Forces 13 101 11 [3,1,10,5,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step158596 : Forces 13 101 11 [3,1,0,5,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158597 : Forces 13 101 11 [3,1,0,5,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step158598 : Forces 13 101 11 [3,1,0,5,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step242209 : Forces 13 101 12 [3,1,0,5,0,0,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step242210 : Forces 13 101 12 [3,1,11,5,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337808 : Forces 13 101 13 [3,1,0,5,11,0,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337809 : Forces 13 101 13 [3,1,12,5,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337810 : Forces 13 101 13 [3,1,0,5,11,12,7,0,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step337811 : Forces 13 101 13 [3,1,0,5,11,0,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242211 : Forces 13 101 12 [3,1,0,5,11,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step337808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337809⟩, True.intro⟩, True.intro⟩, step337810⟩, True.intro⟩, step337811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337812 : Forces 13 101 13 [3,1,0,5,0,11,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337813 : Forces 13 101 13 [3,1,12,5,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337814 : Forces 13 101 13 [3,1,0,5,12,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337815 : Forces 13 101 13 [3,1,0,5,0,11,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242212 : Forces 13 101 12 [3,1,0,5,0,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step337812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337813⟩, True.intro⟩, step337814⟩, True.intro⟩, True.intro⟩, step337815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337816 : Forces 13 101 13 [3,1,0,5,0,0,7,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step337817 : Forces 13 101 13 [3,1,12,5,0,0,7,11,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337818 : Forces 13 101 13 [3,1,0,5,12,0,7,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337819 : Forces 13 101 13 [3,1,0,5,0,12,7,11,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step242213 : Forces 13 101 12 [3,1,0,5,0,0,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step337816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337817⟩, True.intro⟩, step337818⟩, step337819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158599 : Forces 13 101 11 [3,1,0,5,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step242209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242210⟩, True.intro⟩, step242211⟩, step242212⟩, True.intro⟩, step242213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94363 : Forces 13 101 10 [3,1,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step158594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158595⟩, True.intro⟩, step158596⟩, step158597⟩, True.intro⟩, step158598⟩, step158599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46007 : Forces 13 101 9 [3,1,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step94357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94358⟩, True.intro⟩, step94359⟩, step94360⟩, True.intro⟩, step94361⟩, step94362⟩, step94363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20239 : Forces 13 101 8 [3,1,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46007
  decide +kernel

end Pure13L101
