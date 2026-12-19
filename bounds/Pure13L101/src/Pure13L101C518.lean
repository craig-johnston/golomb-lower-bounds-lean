import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62556 : Forces 13 101 10 [1,3,0,5,0,7,0,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62557 : Forces 13 101 10 [1,3,9,5,0,7,0,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step62558 : Forces 13 101 10 [1,3,0,5,9,7,0,0,0,0,2,6] [] Required := by
  refine priced 10003 [(667,p 0x32cb2a92730839441c834618830c2),(333,p 0x32ca6890730739439c824418820c2),(667,p 0x2e9a239ce)] ?_
  decide +kernel

theorem step115222 : Forces 13 101 11 [1,3,0,5,0,7,9,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step115223 : Forces 13 101 11 [1,3,10,5,0,7,9,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step182878 : Forces 13 101 12 [1,3,0,5,10,7,9,0,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step182879 : Forces 13 101 12 [1,3,11,5,10,7,9,0,0,0,2,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step270685 : Forces 13 101 13 [1,3,0,5,10,7,9,11,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step270686 : Forces 13 101 13 [1,3,12,5,10,7,9,11,0,0,2,6] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step270687 : Forces 13 101 13 [1,3,0,5,10,7,9,11,12,0,2,6] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step270688 : Forces 13 101 13 [1,3,0,5,10,7,9,11,0,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step182880 : Forces 13 101 12 [1,3,0,5,10,7,9,11,0,0,2,6] [] Required := by
  refine splitGap ?_ step270685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270687⟩, step270688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270689 : Forces 13 101 13 [1,3,0,5,10,7,9,0,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270690 : Forces 13 101 13 [1,3,12,5,10,7,9,0,11,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step359183 : Forces 13 101 14 [1,3,0,5,10,7,9,12,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359184 : Forces 13 101 14 [1,3,13,5,10,7,9,12,11,0,2,6] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step359185 : Forces 13 101 14 [1,3,0,5,10,7,9,12,11,13,2,6] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step270691 : Forces 13 101 13 [1,3,0,5,10,7,9,12,11,0,2,6] [] Required := by
  refine splitGap ?_ step359183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270692 : Forces 13 101 13 [1,3,0,5,10,7,9,0,11,12,2,6] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step182881 : Forces 13 101 12 [1,3,0,5,10,7,9,0,11,0,2,6] [] Required := by
  refine splitGap ?_ step270689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270691⟩, True.intro⟩, step270692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182882 : Forces 13 101 12 [1,3,0,5,10,7,9,0,0,11,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step115224 : Forces 13 101 11 [1,3,0,5,10,7,9,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step182878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182880⟩, step182881⟩, step182882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182883 : Forces 13 101 12 [1,3,0,5,0,7,9,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step182884 : Forces 13 101 12 [1,3,11,5,0,7,9,10,0,0,2,6] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step182885 : Forces 13 101 12 [1,3,0,5,11,7,9,10,0,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step270693 : Forces 13 101 13 [1,3,0,5,0,7,9,10,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270694 : Forces 13 101 13 [1,3,12,5,0,7,9,10,11,0,2,6] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step270695 : Forces 13 101 13 [1,3,0,5,12,7,9,10,11,0,2,6] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step270696 : Forces 13 101 13 [1,3,0,5,0,7,9,10,11,12,2,6] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step182886 : Forces 13 101 12 [1,3,0,5,0,7,9,10,11,0,2,6] [] Required := by
  refine splitGap ?_ step270693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270694⟩, True.intro⟩, step270695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182887 : Forces 13 101 12 [1,3,0,5,0,7,9,10,0,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115225 : Forces 13 101 11 [1,3,0,5,0,7,9,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step182883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182884⟩, True.intro⟩, step182885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182886⟩, step182887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182888 : Forces 13 101 12 [1,3,0,5,0,7,9,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182889 : Forces 13 101 12 [1,3,11,5,0,7,9,0,10,0,2,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step182890 : Forces 13 101 12 [1,3,0,5,11,7,9,0,10,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step270697 : Forces 13 101 13 [1,3,0,5,0,7,9,11,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270698 : Forces 13 101 13 [1,3,12,5,0,7,9,11,10,0,2,6] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step359186 : Forces 13 101 14 [1,3,0,5,12,7,9,11,10,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359187 : Forces 13 101 14 [1,3,13,5,12,7,9,11,10,0,2,6] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step359188 : Forces 13 101 14 [1,3,0,5,12,7,9,11,10,13,2,6] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step270699 : Forces 13 101 13 [1,3,0,5,12,7,9,11,10,0,2,6] [] Required := by
  refine splitGap ?_ step359186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270700 : Forces 13 101 13 [1,3,0,5,0,7,9,11,10,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step182891 : Forces 13 101 12 [1,3,0,5,0,7,9,11,10,0,2,6] [] Required := by
  refine splitGap ?_ step270697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270698⟩, True.intro⟩, step270699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182892 : Forces 13 101 12 [1,3,0,5,0,7,9,0,10,11,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step115226 : Forces 13 101 11 [1,3,0,5,0,7,9,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step182888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182889⟩, True.intro⟩, step182890⟩, True.intro⟩, True.intro⟩, step182891⟩, True.intro⟩, step182892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182893 : Forces 13 101 12 [1,3,0,5,0,7,9,0,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step182894 : Forces 13 101 12 [1,3,11,5,0,7,9,0,0,10,2,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step182895 : Forces 13 101 12 [1,3,0,5,11,7,9,0,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step359189 : Forces 13 101 14 [1,3,0,5,0,7,9,11,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359190 : Forces 13 101 14 [1,3,13,5,0,7,9,11,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step359191 : Forces 13 101 14 [1,3,0,5,13,7,9,11,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step409235 : Forces 13 101 15 [1,3,0,5,0,7,9,11,13,10,2,6] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409236 : Forces 13 101 15 [1,3,14,5,0,7,9,11,13,10,2,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step434428 : Forces 13 101 16 [1,3,0,5,14,7,9,11,13,10,2,6] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step434429 : Forces 13 101 16 [1,3,15,5,14,7,9,11,13,10,2,6] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step409237 : Forces 13 101 15 [1,3,0,5,14,7,9,11,13,10,2,6] [] Required := by
  refine splitGap ?_ step434428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359192 : Forces 13 101 14 [1,3,0,5,0,7,9,11,13,10,2,6] [] Required := by
  refine splitGap ?_ step409235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409236⟩, True.intro⟩, step409237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270701 : Forces 13 101 13 [1,3,0,5,0,7,9,11,0,10,2,6] [] Required := by
  refine splitGap ?_ step359189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359190⟩, True.intro⟩, step359191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182896 : Forces 13 101 12 [1,3,0,5,0,7,9,11,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step270701
  decide +kernel

theorem step182897 : Forces 13 101 12 [1,3,0,5,0,7,9,0,11,10,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step115227 : Forces 13 101 11 [1,3,0,5,0,7,9,0,0,10,2,6] [] Required := by
  refine splitGap ?_ step182893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182894⟩, True.intro⟩, step182895⟩, True.intro⟩, True.intro⟩, step182896⟩, step182897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62559 : Forces 13 101 10 [1,3,0,5,0,7,9,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115223⟩, True.intro⟩, step115224⟩, True.intro⟩, True.intro⟩, step115225⟩, step115226⟩, step115227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115228 : Forces 13 101 11 [1,3,0,5,0,7,0,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115229 : Forces 13 101 11 [1,3,10,5,0,7,0,9,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step115230 : Forces 13 101 11 [1,3,0,5,10,7,0,9,0,0,2,6] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step182898 : Forces 13 101 12 [1,3,0,5,0,7,10,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step182899 : Forces 13 101 12 [1,3,11,5,0,7,10,9,0,0,2,6] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step270702 : Forces 13 101 13 [1,3,0,5,11,7,10,9,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step270703 : Forces 13 101 13 [1,3,12,5,11,7,10,9,0,0,2,6] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step270704 : Forces 13 101 13 [1,3,0,5,11,7,10,9,12,0,2,6] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step359193 : Forces 13 101 14 [1,3,0,5,11,7,10,9,0,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359194 : Forces 13 101 14 [1,3,13,5,11,7,10,9,0,12,2,6] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step359195 : Forces 13 101 14 [1,3,0,5,11,7,10,9,13,12,2,6] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step270705 : Forces 13 101 13 [1,3,0,5,11,7,10,9,0,12,2,6] [] Required := by
  refine splitGap ?_ step359193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182900 : Forces 13 101 12 [1,3,0,5,11,7,10,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step270702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270704⟩, step270705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270706 : Forces 13 101 13 [1,3,0,5,0,7,10,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270707 : Forces 13 101 13 [1,3,12,5,0,7,10,9,11,0,2,6] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step270708 : Forces 13 101 13 [1,3,0,5,12,7,10,9,11,0,2,6] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step270709 : Forces 13 101 13 [1,3,0,5,0,7,10,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step182901 : Forces 13 101 12 [1,3,0,5,0,7,10,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step270706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270707⟩, True.intro⟩, step270708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182902 : Forces 13 101 12 [1,3,0,5,0,7,10,9,0,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115231 : Forces 13 101 11 [1,3,0,5,0,7,10,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step182898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182899⟩, True.intro⟩, step182900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182901⟩, step182902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182903 : Forces 13 101 12 [1,3,0,5,0,7,0,9,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182904 : Forces 13 101 12 [1,3,11,5,0,7,0,9,10,0,2,6] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step182905 : Forces 13 101 12 [1,3,0,5,11,7,0,9,10,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step270710 : Forces 13 101 13 [1,3,0,5,0,7,11,9,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270711 : Forces 13 101 13 [1,3,12,5,0,7,11,9,10,0,2,6] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step270712 : Forces 13 101 13 [1,3,0,5,12,7,11,9,10,0,2,6] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step270713 : Forces 13 101 13 [1,3,0,5,0,7,11,9,10,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step182906 : Forces 13 101 12 [1,3,0,5,0,7,11,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step270710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270711⟩, True.intro⟩, step270712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182907 : Forces 13 101 12 [1,3,0,5,0,7,0,9,10,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115232 : Forces 13 101 11 [1,3,0,5,0,7,0,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step182903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182904⟩, True.intro⟩, step182905⟩, True.intro⟩, step182906⟩, True.intro⟩, True.intro⟩, step182907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182908 : Forces 13 101 12 [1,3,0,5,0,7,0,9,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182909 : Forces 13 101 12 [1,3,11,5,0,7,0,9,0,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step182910 : Forces 13 101 12 [1,3,0,5,11,7,0,9,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step182911 : Forces 13 101 12 [1,3,0,5,0,7,11,9,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step182912 : Forces 13 101 12 [1,3,0,5,0,7,0,9,11,10,2,6] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115233 : Forces 13 101 11 [1,3,0,5,0,7,0,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step182908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182909⟩, True.intro⟩, step182910⟩, True.intro⟩, step182911⟩, True.intro⟩, step182912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62560 : Forces 13 101 10 [1,3,0,5,0,7,0,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115229⟩, True.intro⟩, step115230⟩, True.intro⟩, step115231⟩, True.intro⟩, step115232⟩, step115233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115234 : Forces 13 101 11 [1,3,0,5,0,7,0,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115235 : Forces 13 101 11 [1,3,10,5,0,7,0,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step182913 : Forces 13 101 12 [1,3,0,5,10,7,0,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182914 : Forces 13 101 12 [1,3,11,5,10,7,0,0,9,0,2,6] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step270714 : Forces 13 101 13 [1,3,0,5,10,7,11,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270715 : Forces 13 101 13 [1,3,12,5,10,7,11,0,9,0,2,6] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step359196 : Forces 13 101 14 [1,3,0,5,10,7,11,12,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359197 : Forces 13 101 14 [1,3,13,5,10,7,11,12,9,0,2,6] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step359198 : Forces 13 101 14 [1,3,0,5,10,7,11,12,9,13,2,6] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step270716 : Forces 13 101 13 [1,3,0,5,10,7,11,12,9,0,2,6] [] Required := by
  refine splitGap ?_ step359196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270717 : Forces 13 101 13 [1,3,0,5,10,7,11,0,9,12,2,6] [] Required := by
  refine priced 7 [(1,p 0x5c941c420c2c418820c2)] ?_
  decide +kernel

theorem step182915 : Forces 13 101 12 [1,3,0,5,10,7,11,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step270714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270716⟩, True.intro⟩, step270717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182916 : Forces 13 101 12 [1,3,0,5,10,7,0,11,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step182917 : Forces 13 101 12 [1,3,0,5,10,7,0,0,9,11,2,6] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step115236 : Forces 13 101 11 [1,3,0,5,10,7,0,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step182913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182915⟩, step182916⟩, True.intro⟩, step182917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182918 : Forces 13 101 12 [1,3,0,5,0,7,10,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step182919 : Forces 13 101 12 [1,3,11,5,0,7,10,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step270718 : Forces 13 101 13 [1,3,0,5,11,7,10,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270719 : Forces 13 101 13 [1,3,12,5,11,7,10,0,9,0,2,6] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step359199 : Forces 13 101 14 [1,3,0,5,11,7,10,12,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359200 : Forces 13 101 14 [1,3,13,5,11,7,10,12,9,0,2,6] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step359201 : Forces 13 101 14 [1,3,0,5,11,7,10,12,9,13,2,6] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step270720 : Forces 13 101 13 [1,3,0,5,11,7,10,12,9,0,2,6] [] Required := by
  refine splitGap ?_ step359199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270721 : Forces 13 101 13 [1,3,0,5,11,7,10,0,9,12,2,6] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step182920 : Forces 13 101 12 [1,3,0,5,11,7,10,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step270718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270720⟩, True.intro⟩, step270721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270722 : Forces 13 101 13 [1,3,0,5,0,7,10,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270723 : Forces 13 101 13 [1,3,12,5,0,7,10,11,9,0,2,6] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step270724 : Forces 13 101 13 [1,3,0,5,12,7,10,11,9,0,2,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step270725 : Forces 13 101 13 [1,3,0,5,0,7,10,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step182921 : Forces 13 101 12 [1,3,0,5,0,7,10,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step270722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270723⟩, True.intro⟩, step270724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182922 : Forces 13 101 12 [1,3,0,5,0,7,10,0,9,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115237 : Forces 13 101 11 [1,3,0,5,0,7,10,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step182918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182919⟩, True.intro⟩, step182920⟩, True.intro⟩, True.intro⟩, step182921⟩, True.intro⟩, step182922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182923 : Forces 13 101 12 [1,3,0,5,0,7,0,10,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182924 : Forces 13 101 12 [1,3,11,5,0,7,0,10,9,0,2,6] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step182925 : Forces 13 101 12 [1,3,0,5,11,7,0,10,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step270726 : Forces 13 101 13 [1,3,0,5,0,7,11,10,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step270727 : Forces 13 101 13 [1,3,12,5,0,7,11,10,9,0,2,6] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step270728 : Forces 13 101 13 [1,3,0,5,12,7,11,10,9,0,2,6] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step270729 : Forces 13 101 13 [1,3,0,5,0,7,11,10,9,12,2,6] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step182926 : Forces 13 101 12 [1,3,0,5,0,7,11,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step270726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270727⟩, True.intro⟩, step270728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182927 : Forces 13 101 12 [1,3,0,5,0,7,0,10,9,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115238 : Forces 13 101 11 [1,3,0,5,0,7,0,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step182923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182924⟩, True.intro⟩, step182925⟩, True.intro⟩, step182926⟩, True.intro⟩, True.intro⟩, step182927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115239 : Forces 13 101 11 [1,3,0,5,0,7,0,0,9,10,2,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x4d11ce61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62561 : Forces 13 101 10 [1,3,0,5,0,7,0,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115235⟩, True.intro⟩, step115236⟩, True.intro⟩, step115237⟩, step115238⟩, True.intro⟩, step115239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62562 : Forces 13 101 10 [1,3,0,5,0,7,0,0,0,9,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x194d120e61a314824418820c2),(1666,p 0x1344739c294a),(1667,p 0x44739c294a)] ?_
  decide +kernel

theorem step29405 : Forces 13 101 9 [1,3,0,5,0,7,0,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62557⟩, True.intro⟩, step62558⟩, True.intro⟩, step62559⟩, step62560⟩, step62561⟩, step62562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13487 : Forces 13 101 8 [1,3,0,5,0,7,0,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29405
  decide +kernel

end Pure13L101
