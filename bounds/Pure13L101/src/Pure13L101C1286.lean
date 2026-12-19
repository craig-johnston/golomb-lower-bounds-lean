import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step140231 : Forces 13 101 11 [1,4,0,7,0,9,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step140232 : Forces 13 101 11 [1,4,10,7,0,9,3,0,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061e2948)] ?_
  decide +kernel

theorem step217662 : Forces 13 101 12 [1,4,0,7,10,9,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step217663 : Forces 13 101 12 [1,4,11,7,10,9,3,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step382089 : Forces 13 101 14 [1,4,0,7,10,9,3,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382090 : Forces 13 101 14 [1,4,13,7,10,9,3,11,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step439675 : Forces 13 101 16 [1,4,0,7,10,9,3,11,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439676 : Forces 13 101 16 [1,4,15,7,10,9,3,11,13,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step439677 : Forces 13 101 16 [1,4,0,7,10,9,3,11,13,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421051 : Forces 13 101 15 [1,4,0,7,10,9,3,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step439675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382091 : Forces 13 101 14 [1,4,0,7,10,9,3,11,13,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421051
  decide +kernel

theorem step382092 : Forces 13 101 14 [1,4,0,7,10,9,3,11,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310665 : Forces 13 101 13 [1,4,0,7,10,9,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step382089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382091⟩, step382092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217664 : Forces 13 101 12 [1,4,0,7,10,9,3,11,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310665
  decide +kernel

theorem step382093 : Forces 13 101 14 [1,4,0,7,10,9,3,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382094 : Forces 13 101 14 [1,4,13,7,10,9,3,0,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step421052 : Forces 13 101 15 [1,4,0,7,10,9,3,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421053 : Forces 13 101 15 [1,4,14,7,10,9,3,13,11,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step421054 : Forces 13 101 15 [1,4,0,7,10,9,3,13,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step382095 : Forces 13 101 14 [1,4,0,7,10,9,3,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step421052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382096 : Forces 13 101 14 [1,4,0,7,10,9,3,0,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310666 : Forces 13 101 13 [1,4,0,7,10,9,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step382093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382095⟩, True.intro⟩, step382096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217665 : Forces 13 101 12 [1,4,0,7,10,9,3,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310666
  decide +kernel

theorem step217666 : Forces 13 101 12 [1,4,0,7,10,9,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step140233 : Forces 13 101 11 [1,4,0,7,10,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step217662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217664⟩, step217665⟩, step217666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217667 : Forces 13 101 12 [1,4,0,7,0,9,3,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step217668 : Forces 13 101 12 [1,4,11,7,0,9,3,10,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step421055 : Forces 13 101 15 [1,4,0,7,11,9,3,10,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step421056 : Forces 13 101 15 [1,4,14,7,11,9,3,10,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step421057 : Forces 13 101 15 [1,4,0,7,11,9,3,10,14,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step421058 : Forces 13 101 15 [1,4,0,7,11,9,3,10,0,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382097 : Forces 13 101 14 [1,4,0,7,11,9,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step421055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421057⟩, step421058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310667 : Forces 13 101 13 [1,4,0,7,11,9,3,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382097
  decide +kernel

theorem step217669 : Forces 13 101 12 [1,4,0,7,11,9,3,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310667
  decide +kernel

theorem step421059 : Forces 13 101 15 [1,4,0,7,0,9,3,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421060 : Forces 13 101 15 [1,4,14,7,0,9,3,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step421061 : Forces 13 101 15 [1,4,0,7,14,9,3,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step421062 : Forces 13 101 15 [1,4,0,7,0,9,3,10,11,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382098 : Forces 13 101 14 [1,4,0,7,0,9,3,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step421059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421060⟩, True.intro⟩, step421061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310668 : Forces 13 101 13 [1,4,0,7,0,9,3,10,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382098
  decide +kernel

theorem step217670 : Forces 13 101 12 [1,4,0,7,0,9,3,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310668
  decide +kernel

theorem step421063 : Forces 13 101 15 [1,4,0,7,0,9,3,10,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421064 : Forces 13 101 15 [1,4,14,7,0,9,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step439678 : Forces 13 101 16 [1,4,0,7,14,9,3,10,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439679 : Forces 13 101 16 [1,4,15,7,14,9,3,10,0,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step439680 : Forces 13 101 16 [1,4,0,7,14,9,3,10,15,11,6,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step421065 : Forces 13 101 15 [1,4,0,7,14,9,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step439678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439681 : Forces 13 101 16 [1,4,0,7,0,9,3,10,14,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step439682 : Forces 13 101 16 [1,4,15,7,0,9,3,10,14,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step439683 : Forces 13 101 16 [1,4,0,7,15,9,3,10,14,11,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step421066 : Forces 13 101 15 [1,4,0,7,0,9,3,10,14,11,6,2] [] Required := by
  refine splitGap ?_ step439681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439682⟩, True.intro⟩, step439683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382099 : Forces 13 101 14 [1,4,0,7,0,9,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step421063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421064⟩, True.intro⟩, step421065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310669 : Forces 13 101 13 [1,4,0,7,0,9,3,10,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step382099
  decide +kernel

theorem step217671 : Forces 13 101 12 [1,4,0,7,0,9,3,10,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step310669
  decide +kernel

theorem step140234 : Forces 13 101 11 [1,4,0,7,0,9,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step217667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217668⟩, True.intro⟩, step217669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217670⟩, step217671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217672 : Forces 13 101 12 [1,4,0,7,0,9,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step382100 : Forces 13 101 14 [1,4,11,7,0,9,3,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step382101 : Forces 13 101 14 [1,4,11,7,13,9,3,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step382102 : Forces 13 101 14 [1,4,11,7,0,9,3,13,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step382103 : Forces 13 101 14 [1,4,11,7,0,9,3,0,10,13,6,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step310670 : Forces 13 101 13 [1,4,11,7,0,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step382100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382101⟩, True.intro⟩, True.intro⟩, step382102⟩, True.intro⟩, step382103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217673 : Forces 13 101 12 [1,4,11,7,0,9,3,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310670
  decide +kernel

theorem step382104 : Forces 13 101 14 [1,4,0,7,11,9,3,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step382105 : Forces 13 101 14 [1,4,13,7,11,9,3,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step382106 : Forces 13 101 14 [1,4,0,7,11,9,3,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step382107 : Forces 13 101 14 [1,4,0,7,11,9,3,0,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step310671 : Forces 13 101 13 [1,4,0,7,11,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step382104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382106⟩, True.intro⟩, step382107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217674 : Forces 13 101 12 [1,4,0,7,11,9,3,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310671
  decide +kernel

theorem step382108 : Forces 13 101 14 [1,4,0,7,0,9,3,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step382109 : Forces 13 101 14 [1,4,13,7,0,9,3,11,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step439684 : Forces 13 101 16 [1,4,0,7,13,9,3,11,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439685 : Forces 13 101 16 [1,4,15,7,13,9,3,11,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step439686 : Forces 13 101 16 [1,4,0,7,13,9,3,11,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421067 : Forces 13 101 15 [1,4,0,7,13,9,3,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step439684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382110 : Forces 13 101 14 [1,4,0,7,13,9,3,11,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421067
  decide +kernel

theorem step382111 : Forces 13 101 14 [1,4,0,7,0,9,3,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step310672 : Forces 13 101 13 [1,4,0,7,0,9,3,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step382108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382109⟩, True.intro⟩, step382110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217675 : Forces 13 101 12 [1,4,0,7,0,9,3,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step310672
  decide +kernel

theorem step382112 : Forces 13 101 14 [1,4,0,7,0,9,3,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382113 : Forces 13 101 14 [1,4,13,7,0,9,3,0,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382114 : Forces 13 101 14 [1,4,0,7,13,9,3,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step421068 : Forces 13 101 15 [1,4,0,7,0,9,3,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421069 : Forces 13 101 15 [1,4,14,7,0,9,3,13,10,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421070 : Forces 13 101 15 [1,4,0,7,14,9,3,13,10,11,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step382115 : Forces 13 101 14 [1,4,0,7,0,9,3,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step421068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421069⟩, True.intro⟩, step421070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310673 : Forces 13 101 13 [1,4,0,7,0,9,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step382112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382113⟩, True.intro⟩, step382114⟩, True.intro⟩, True.intro⟩, step382115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217676 : Forces 13 101 12 [1,4,0,7,0,9,3,0,10,11,6,2] [] Required := by
  refine advance 5 7 ?_ step310673
  decide +kernel

theorem step140235 : Forces 13 101 11 [1,4,0,7,0,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step217672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217673⟩, True.intro⟩, step217674⟩, True.intro⟩, True.intro⟩, step217675⟩, True.intro⟩, step217676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217677 : Forces 13 101 12 [1,4,0,7,0,9,3,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step217678 : Forces 13 101 12 [1,4,11,7,0,9,3,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step217679 : Forces 13 101 12 [1,4,0,7,11,9,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step382116 : Forces 13 101 14 [1,4,0,7,0,9,3,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382117 : Forces 13 101 14 [1,4,13,7,0,9,3,11,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step439687 : Forces 13 101 16 [1,4,0,7,13,9,3,11,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439688 : Forces 13 101 16 [1,4,15,7,13,9,3,11,0,10,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step439689 : Forces 13 101 16 [1,4,0,7,13,9,3,11,15,10,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step421071 : Forces 13 101 15 [1,4,0,7,13,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step439687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382118 : Forces 13 101 14 [1,4,0,7,13,9,3,11,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step421071
  decide +kernel

theorem step382119 : Forces 13 101 14 [1,4,0,7,0,9,3,11,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step310674 : Forces 13 101 13 [1,4,0,7,0,9,3,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step382116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382117⟩, True.intro⟩, step382118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217680 : Forces 13 101 12 [1,4,0,7,0,9,3,11,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step310674
  decide +kernel

theorem step382120 : Forces 13 101 14 [1,4,0,7,0,9,3,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382121 : Forces 13 101 14 [1,4,13,7,0,9,3,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step382122 : Forces 13 101 14 [1,4,0,7,13,9,3,0,11,10,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step382123 : Forces 13 101 14 [1,4,0,7,0,9,3,13,11,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step310675 : Forces 13 101 13 [1,4,0,7,0,9,3,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step382120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382121⟩, True.intro⟩, step382122⟩, True.intro⟩, True.intro⟩, step382123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217681 : Forces 13 101 12 [1,4,0,7,0,9,3,0,11,10,6,2] [] Required := by
  refine advance 5 7 ?_ step310675
  decide +kernel

theorem step140236 : Forces 13 101 11 [1,4,0,7,0,9,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step217677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217678⟩, True.intro⟩, step217679⟩, True.intro⟩, True.intro⟩, step217680⟩, step217681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79743 : Forces 13 101 10 [1,4,0,7,0,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step140231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140232⟩, True.intro⟩, step140233⟩, True.intro⟩, True.intro⟩, step140234⟩, step140235⟩, step140236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140237 : Forces 13 101 11 [1,4,0,7,0,0,3,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step140238 : Forces 13 101 11 [1,4,10,7,0,0,3,9,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step217682 : Forces 13 101 12 [1,4,0,7,10,0,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217683 : Forces 13 101 12 [1,4,11,7,10,0,3,9,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0xcaa4a50252722398a),(1428,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step382124 : Forces 13 101 14 [1,4,0,7,10,11,3,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step382125 : Forces 13 101 14 [1,4,13,7,10,11,3,9,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step439690 : Forces 13 101 16 [1,4,0,7,10,11,3,9,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439691 : Forces 13 101 16 [1,4,15,7,10,11,3,9,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step439692 : Forces 13 101 16 [1,4,0,7,10,11,3,9,13,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421072 : Forces 13 101 15 [1,4,0,7,10,11,3,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step439690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382126 : Forces 13 101 14 [1,4,0,7,10,11,3,9,13,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421072
  decide +kernel

theorem step382127 : Forces 13 101 14 [1,4,0,7,10,11,3,9,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step310676 : Forces 13 101 13 [1,4,0,7,10,11,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step382124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382126⟩, step382127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217684 : Forces 13 101 12 [1,4,0,7,10,11,3,9,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310676
  decide +kernel

theorem step382128 : Forces 13 101 14 [1,4,0,7,10,0,3,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382129 : Forces 13 101 14 [1,4,13,7,10,0,3,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step382130 : Forces 13 101 14 [1,4,0,7,10,13,3,9,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step421073 : Forces 13 101 15 [1,4,0,7,10,0,3,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421074 : Forces 13 101 15 [1,4,14,7,10,0,3,9,11,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step421075 : Forces 13 101 15 [1,4,0,7,10,14,3,9,11,13,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step382131 : Forces 13 101 14 [1,4,0,7,10,0,3,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step421073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421074⟩, True.intro⟩, True.intro⟩, step421075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310677 : Forces 13 101 13 [1,4,0,7,10,0,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step382128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382129⟩, True.intro⟩, True.intro⟩, step382130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217685 : Forces 13 101 12 [1,4,0,7,10,0,3,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310677
  decide +kernel

theorem step217686 : Forces 13 101 12 [1,4,0,7,10,0,3,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step140239 : Forces 13 101 11 [1,4,0,7,10,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step217682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217683⟩, True.intro⟩, True.intro⟩, step217684⟩, True.intro⟩, True.intro⟩, step217685⟩, step217686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217687 : Forces 13 101 12 [1,4,0,7,0,10,3,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step217688 : Forces 13 101 12 [1,4,11,7,0,10,3,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step421076 : Forces 13 101 15 [1,4,0,7,11,10,3,9,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step421077 : Forces 13 101 15 [1,4,14,7,11,10,3,9,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step439693 : Forces 13 101 16 [1,4,0,7,11,10,3,9,14,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439694 : Forces 13 101 16 [1,4,15,7,11,10,3,9,14,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step439695 : Forces 13 101 16 [1,4,0,7,11,10,3,9,14,15,6,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step421078 : Forces 13 101 15 [1,4,0,7,11,10,3,9,14,0,6,2] [] Required := by
  refine splitGap ?_ step439693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421079 : Forces 13 101 15 [1,4,0,7,11,10,3,9,0,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382132 : Forces 13 101 14 [1,4,0,7,11,10,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step421076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421078⟩, step421079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310678 : Forces 13 101 13 [1,4,0,7,11,10,3,9,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382132
  decide +kernel

theorem step217689 : Forces 13 101 12 [1,4,0,7,11,10,3,9,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310678
  decide +kernel

theorem step421080 : Forces 13 101 15 [1,4,0,7,0,10,3,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step439696 : Forces 13 101 16 [1,4,14,7,0,10,3,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step439697 : Forces 13 101 16 [1,4,14,7,15,10,3,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step439698 : Forces 13 101 16 [1,4,14,7,0,10,3,9,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step421081 : Forces 13 101 15 [1,4,14,7,0,10,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step439696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439699 : Forces 13 101 16 [1,4,0,7,14,10,3,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439700 : Forces 13 101 16 [1,4,15,7,14,10,3,9,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439701 : Forces 13 101 16 [1,4,0,7,14,10,3,9,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step421082 : Forces 13 101 15 [1,4,0,7,14,10,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step439699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421083 : Forces 13 101 15 [1,4,0,7,0,10,3,9,11,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step382133 : Forces 13 101 14 [1,4,0,7,0,10,3,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step421080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421081⟩, True.intro⟩, step421082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310679 : Forces 13 101 13 [1,4,0,7,0,10,3,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382133
  decide +kernel

theorem step217690 : Forces 13 101 12 [1,4,0,7,0,10,3,9,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310679
  decide +kernel

theorem step421084 : Forces 13 101 15 [1,4,0,7,0,10,3,9,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421085 : Forces 13 101 15 [1,4,14,7,0,10,3,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step439702 : Forces 13 101 16 [1,4,0,7,14,10,3,9,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439703 : Forces 13 101 16 [1,4,15,7,14,10,3,9,0,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step439704 : Forces 13 101 16 [1,4,0,7,14,10,3,9,15,11,6,2] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step421086 : Forces 13 101 15 [1,4,0,7,14,10,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step439702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439705 : Forces 13 101 16 [1,4,0,7,0,10,3,9,14,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step439706 : Forces 13 101 16 [1,4,15,7,0,10,3,9,14,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step439707 : Forces 13 101 16 [1,4,0,7,15,10,3,9,14,11,6,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step421087 : Forces 13 101 15 [1,4,0,7,0,10,3,9,14,11,6,2] [] Required := by
  refine splitGap ?_ step439705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439706⟩, True.intro⟩, step439707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382134 : Forces 13 101 14 [1,4,0,7,0,10,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step421084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421085⟩, True.intro⟩, step421086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310680 : Forces 13 101 13 [1,4,0,7,0,10,3,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step382134
  decide +kernel

theorem step217691 : Forces 13 101 12 [1,4,0,7,0,10,3,9,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step310680
  decide +kernel

theorem step140240 : Forces 13 101 11 [1,4,0,7,0,10,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step217687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217688⟩, True.intro⟩, step217689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217690⟩, step217691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217692 : Forces 13 101 12 [1,4,0,7,0,0,3,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step217693 : Forces 13 101 12 [1,4,11,7,0,0,3,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step382135 : Forces 13 101 14 [1,4,0,7,11,0,3,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382136 : Forces 13 101 14 [1,4,13,7,11,0,3,9,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421088 : Forces 13 101 15 [1,4,0,7,11,13,3,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421089 : Forces 13 101 15 [1,4,14,7,11,13,3,9,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step421090 : Forces 13 101 15 [1,4,0,7,11,13,3,9,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382137 : Forces 13 101 14 [1,4,0,7,11,13,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step421088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382138 : Forces 13 101 14 [1,4,0,7,11,0,3,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310681 : Forces 13 101 13 [1,4,0,7,11,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step382135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382136⟩, True.intro⟩, True.intro⟩, step382137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217694 : Forces 13 101 12 [1,4,0,7,11,0,3,9,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310681
  decide +kernel

theorem step382139 : Forces 13 101 14 [1,4,0,7,0,11,3,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step439708 : Forces 13 101 16 [1,4,13,7,0,11,3,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step439709 : Forces 13 101 16 [1,4,13,7,15,11,3,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step439710 : Forces 13 101 16 [1,4,13,7,0,11,3,9,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421091 : Forces 13 101 15 [1,4,13,7,0,11,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step439708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382140 : Forces 13 101 14 [1,4,13,7,0,11,3,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421091
  decide +kernel

theorem step439711 : Forces 13 101 16 [1,4,0,7,13,11,3,9,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439712 : Forces 13 101 16 [1,4,15,7,13,11,3,9,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step439713 : Forces 13 101 16 [1,4,0,7,13,11,3,9,10,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421092 : Forces 13 101 15 [1,4,0,7,13,11,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step439711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382141 : Forces 13 101 14 [1,4,0,7,13,11,3,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421092
  decide +kernel

theorem step382142 : Forces 13 101 14 [1,4,0,7,0,11,3,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310682 : Forces 13 101 13 [1,4,0,7,0,11,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step382139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382140⟩, True.intro⟩, step382141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217695 : Forces 13 101 12 [1,4,0,7,0,11,3,9,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step310682
  decide +kernel

theorem step217696 : Forces 13 101 12 [1,4,0,7,0,0,3,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step140241 : Forces 13 101 11 [1,4,0,7,0,0,3,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step217692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217693⟩, True.intro⟩, step217694⟩, step217695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217697 : Forces 13 101 12 [1,4,0,7,0,0,3,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step217698 : Forces 13 101 12 [1,4,11,7,0,0,3,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step217699 : Forces 13 101 12 [1,4,0,7,11,0,3,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step382143 : Forces 13 101 14 [1,4,0,7,0,11,3,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382144 : Forces 13 101 14 [1,4,13,7,0,11,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step439714 : Forces 13 101 16 [1,4,0,7,13,11,3,9,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439715 : Forces 13 101 16 [1,4,15,7,13,11,3,9,0,10,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step439716 : Forces 13 101 16 [1,4,0,7,13,11,3,9,15,10,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step421093 : Forces 13 101 15 [1,4,0,7,13,11,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step439714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382145 : Forces 13 101 14 [1,4,0,7,13,11,3,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step421093
  decide +kernel

theorem step382146 : Forces 13 101 14 [1,4,0,7,0,11,3,9,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step310683 : Forces 13 101 13 [1,4,0,7,0,11,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step382143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382144⟩, True.intro⟩, step382145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217700 : Forces 13 101 12 [1,4,0,7,0,11,3,9,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step310683
  decide +kernel

theorem step217701 : Forces 13 101 12 [1,4,0,7,0,0,3,9,11,10,6,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step140242 : Forces 13 101 11 [1,4,0,7,0,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step217697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217698⟩, True.intro⟩, step217699⟩, step217700⟩, True.intro⟩, True.intro⟩, step217701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79744 : Forces 13 101 10 [1,4,0,7,0,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step140237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140238⟩, True.intro⟩, step140239⟩, step140240⟩, True.intro⟩, True.intro⟩, step140241⟩, step140242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140243 : Forces 13 101 11 [1,4,0,7,0,0,3,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217702 : Forces 13 101 12 [1,4,10,7,0,0,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step217703 : Forces 13 101 12 [1,4,10,7,11,0,3,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step217704 : Forces 13 101 12 [1,4,10,7,0,11,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217705 : Forces 13 101 12 [1,4,10,7,0,0,3,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step217706 : Forces 13 101 12 [1,4,10,7,0,0,3,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step140244 : Forces 13 101 11 [1,4,10,7,0,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step217702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217703⟩, step217704⟩, True.intro⟩, step217705⟩, True.intro⟩, step217706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217707 : Forces 13 101 12 [1,4,0,7,10,0,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217708 : Forces 13 101 12 [1,4,11,7,10,0,3,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step310684 : Forces 13 101 13 [1,4,0,7,10,11,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310685 : Forces 13 101 13 [1,4,12,7,10,11,3,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step310686 : Forces 13 101 13 [1,4,0,7,10,11,3,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step310687 : Forces 13 101 13 [1,4,0,7,10,11,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step217709 : Forces 13 101 12 [1,4,0,7,10,11,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310686⟩, True.intro⟩, step310687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310688 : Forces 13 101 13 [1,4,0,7,10,0,3,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310689 : Forces 13 101 13 [1,4,12,7,10,0,3,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step382147 : Forces 13 101 14 [1,4,0,7,10,12,3,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step382148 : Forces 13 101 14 [1,4,13,7,10,12,3,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step382149 : Forces 13 101 14 [1,4,0,7,10,12,3,11,9,13,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step310690 : Forces 13 101 13 [1,4,0,7,10,12,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step382147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310691 : Forces 13 101 13 [1,4,0,7,10,0,3,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217710 : Forces 13 101 12 [1,4,0,7,10,0,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step310688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310689⟩, True.intro⟩, True.intro⟩, step310690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217711 : Forces 13 101 12 [1,4,0,7,10,0,3,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step140245 : Forces 13 101 11 [1,4,0,7,10,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step217707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217708⟩, True.intro⟩, True.intro⟩, step217709⟩, True.intro⟩, step217710⟩, True.intro⟩, step217711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217712 : Forces 13 101 12 [1,4,0,7,0,10,3,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step310692 : Forces 13 101 13 [1,4,11,7,0,10,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step310693 : Forces 13 101 13 [1,4,11,7,12,10,3,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step310694 : Forces 13 101 13 [1,4,11,7,0,10,3,12,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step310695 : Forces 13 101 13 [1,4,11,7,0,10,3,0,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step217713 : Forces 13 101 12 [1,4,11,7,0,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310693⟩, True.intro⟩, True.intro⟩, step310694⟩, True.intro⟩, step310695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310696 : Forces 13 101 13 [1,4,0,7,11,10,3,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310697 : Forces 13 101 13 [1,4,12,7,11,10,3,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step310698 : Forces 13 101 13 [1,4,0,7,11,10,3,12,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step310699 : Forces 13 101 13 [1,4,0,7,11,10,3,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step217714 : Forces 13 101 12 [1,4,0,7,11,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step310696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310698⟩, True.intro⟩, step310699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310700 : Forces 13 101 13 [1,4,0,7,0,10,3,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step310701 : Forces 13 101 13 [1,4,12,7,0,10,3,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step439717 : Forces 13 101 16 [1,4,0,7,12,10,3,11,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439718 : Forces 13 101 16 [1,4,15,7,12,10,3,11,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439719 : Forces 13 101 16 [1,4,0,7,12,10,3,11,9,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step421094 : Forces 13 101 15 [1,4,0,7,12,10,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step439717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382150 : Forces 13 101 14 [1,4,0,7,12,10,3,11,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step421094
  decide +kernel

theorem step310702 : Forces 13 101 13 [1,4,0,7,12,10,3,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step382150
  decide +kernel

theorem step310703 : Forces 13 101 13 [1,4,0,7,0,10,3,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217715 : Forces 13 101 12 [1,4,0,7,0,10,3,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step310700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310701⟩, True.intro⟩, step310702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310704 : Forces 13 101 13 [1,4,0,7,0,10,3,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310705 : Forces 13 101 13 [1,4,12,7,0,10,3,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step310706 : Forces 13 101 13 [1,4,0,7,12,10,3,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step421095 : Forces 13 101 15 [1,4,0,7,0,10,3,12,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421096 : Forces 13 101 15 [1,4,14,7,0,10,3,12,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421097 : Forces 13 101 15 [1,4,0,7,14,10,3,12,9,11,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step382151 : Forces 13 101 14 [1,4,0,7,0,10,3,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step421095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421096⟩, True.intro⟩, step421097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310707 : Forces 13 101 13 [1,4,0,7,0,10,3,12,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step382151
  decide +kernel

theorem step217716 : Forces 13 101 12 [1,4,0,7,0,10,3,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step310704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310705⟩, True.intro⟩, step310706⟩, True.intro⟩, True.intro⟩, step310707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140246 : Forces 13 101 11 [1,4,0,7,0,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step217712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217713⟩, True.intro⟩, step217714⟩, True.intro⟩, True.intro⟩, step217715⟩, True.intro⟩, step217716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217717 : Forces 13 101 12 [1,4,0,7,0,0,3,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step217718 : Forces 13 101 12 [1,4,11,7,0,0,3,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step310708 : Forces 13 101 13 [1,4,0,7,11,0,3,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310709 : Forces 13 101 13 [1,4,12,7,11,0,3,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step421098 : Forces 13 101 15 [1,4,0,7,11,12,3,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421099 : Forces 13 101 15 [1,4,14,7,11,12,3,10,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step421100 : Forces 13 101 15 [1,4,0,7,11,12,3,10,9,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step382152 : Forces 13 101 14 [1,4,0,7,11,12,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step421098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310710 : Forces 13 101 13 [1,4,0,7,11,12,3,10,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382152
  decide +kernel

theorem step310711 : Forces 13 101 13 [1,4,0,7,11,0,3,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step217719 : Forces 13 101 12 [1,4,0,7,11,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step310708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310709⟩, True.intro⟩, True.intro⟩, step310710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310712 : Forces 13 101 13 [1,4,0,7,0,11,3,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step310713 : Forces 13 101 13 [1,4,12,7,0,11,3,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step310714 : Forces 13 101 13 [1,4,0,7,12,11,3,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step310715 : Forces 13 101 13 [1,4,0,7,0,11,3,10,9,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step217720 : Forces 13 101 12 [1,4,0,7,0,11,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step310712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310713⟩, True.intro⟩, step310714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217721 : Forces 13 101 12 [1,4,0,7,0,0,3,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step140247 : Forces 13 101 11 [1,4,0,7,0,0,3,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step217717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217718⟩, True.intro⟩, step217719⟩, step217720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217722 : Forces 13 101 12 [1,4,0,7,0,0,3,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217723 : Forces 13 101 12 [1,4,11,7,0,0,3,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step217724 : Forces 13 101 12 [1,4,0,7,11,0,3,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step310716 : Forces 13 101 13 [1,4,0,7,0,11,3,0,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310717 : Forces 13 101 13 [1,4,12,7,0,11,3,0,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step310718 : Forces 13 101 13 [1,4,0,7,12,11,3,0,9,10,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step310719 : Forces 13 101 13 [1,4,0,7,0,11,3,12,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step217725 : Forces 13 101 12 [1,4,0,7,0,11,3,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step310716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310717⟩, True.intro⟩, step310718⟩, True.intro⟩, True.intro⟩, step310719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217726 : Forces 13 101 12 [1,4,0,7,0,0,3,11,9,10,6,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step140248 : Forces 13 101 11 [1,4,0,7,0,0,3,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step217722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217723⟩, True.intro⟩, step217724⟩, step217725⟩, True.intro⟩, step217726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79745 : Forces 13 101 10 [1,4,0,7,0,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step140243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140244⟩, True.intro⟩, step140245⟩, step140246⟩, True.intro⟩, step140247⟩, True.intro⟩, step140248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140249 : Forces 13 101 11 [1,4,0,7,0,0,3,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step140250 : Forces 13 101 11 [1,4,10,7,0,0,3,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step140251 : Forces 13 101 11 [1,4,0,7,10,0,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step217727 : Forces 13 101 12 [1,4,0,7,0,10,3,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step217728 : Forces 13 101 12 [1,4,11,7,0,10,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310720 : Forces 13 101 13 [1,4,0,7,11,10,3,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step310721 : Forces 13 101 13 [1,4,12,7,11,10,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310722 : Forces 13 101 13 [1,4,0,7,11,10,3,12,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step310723 : Forces 13 101 13 [1,4,0,7,11,10,3,0,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step217729 : Forces 13 101 12 [1,4,0,7,11,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step310720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310722⟩, step310723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310724 : Forces 13 101 13 [1,4,0,7,0,10,3,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step310725 : Forces 13 101 13 [1,4,12,7,0,10,3,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step447342 : Forces 13 101 17 [1,4,0,7,12,10,3,11,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450720 : Forces 13 101 19 [1,4,16,7,12,10,3,11,0,9,6,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450721 : Forces 13 101 19 [1,4,16,7,12,10,3,11,18,9,6,2] [] Required := by
  refine collision 2 5 8 12 35 ?_
  decide +kernel

theorem step450038 : Forces 13 101 18 [1,4,16,7,12,10,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step450720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447343 : Forces 13 101 17 [1,4,16,7,12,10,3,11,0,9,6,2] [] Required := by
  refine advance 9 12 ?_ step450038
  decide +kernel

theorem step447344 : Forces 13 101 17 [1,4,0,7,12,10,3,11,16,9,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step439720 : Forces 13 101 16 [1,4,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step447342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421101 : Forces 13 101 15 [1,4,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step439720
  decide +kernel

theorem step382153 : Forces 13 101 14 [1,4,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step421101
  decide +kernel

theorem step310726 : Forces 13 101 13 [1,4,0,7,12,10,3,11,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step382153
  decide +kernel

theorem step447345 : Forces 13 101 17 [1,4,0,7,0,10,3,11,12,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447346 : Forces 13 101 17 [1,4,16,7,0,10,3,11,12,9,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step447347 : Forces 13 101 17 [1,4,0,7,16,10,3,11,12,9,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439721 : Forces 13 101 16 [1,4,0,7,0,10,3,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step447345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447346⟩, True.intro⟩, step447347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421102 : Forces 13 101 15 [1,4,0,7,0,10,3,11,12,9,6,2] [] Required := by
  refine advance 9 11 ?_ step439721
  decide +kernel

theorem step382154 : Forces 13 101 14 [1,4,0,7,0,10,3,11,12,9,6,2] [] Required := by
  refine advance 6 8 ?_ step421102
  decide +kernel

theorem step310727 : Forces 13 101 13 [1,4,0,7,0,10,3,11,12,9,6,2] [] Required := by
  refine advance 5 7 ?_ step382154
  decide +kernel

theorem step217730 : Forces 13 101 12 [1,4,0,7,0,10,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step310724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310725⟩, True.intro⟩, step310726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310728 : Forces 13 101 13 [1,4,0,7,0,10,3,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310729 : Forces 13 101 13 [1,4,12,7,0,10,3,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step421103 : Forces 13 101 15 [1,4,0,7,12,10,3,0,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421104 : Forces 13 101 15 [1,4,14,7,12,10,3,0,11,9,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step421105 : Forces 13 101 15 [1,4,0,7,12,10,3,14,11,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step382155 : Forces 13 101 14 [1,4,0,7,12,10,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step421103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310730 : Forces 13 101 13 [1,4,0,7,12,10,3,0,11,9,6,2] [] Required := by
  refine advance 5 7 ?_ step382155
  decide +kernel

theorem step310731 : Forces 13 101 13 [1,4,0,7,0,10,3,12,11,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217731 : Forces 13 101 12 [1,4,0,7,0,10,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step310728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310729⟩, True.intro⟩, step310730⟩, True.intro⟩, True.intro⟩, step310731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140252 : Forces 13 101 11 [1,4,0,7,0,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step217727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217728⟩, True.intro⟩, step217729⟩, True.intro⟩, True.intro⟩, step217730⟩, step217731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217732 : Forces 13 101 12 [1,4,0,7,0,0,3,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step217733 : Forces 13 101 12 [1,4,11,7,0,0,3,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310732 : Forces 13 101 13 [1,4,0,7,11,0,3,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310733 : Forces 13 101 13 [1,4,12,7,11,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310734 : Forces 13 101 13 [1,4,0,7,11,12,3,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310735 : Forces 13 101 13 [1,4,0,7,11,0,3,10,12,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217734 : Forces 13 101 12 [1,4,0,7,11,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step310732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310733⟩, True.intro⟩, True.intro⟩, step310734⟩, True.intro⟩, True.intro⟩, step310735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310736 : Forces 13 101 13 [1,4,0,7,0,11,3,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step310737 : Forces 13 101 13 [1,4,12,7,0,11,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step447348 : Forces 13 101 17 [1,4,0,7,12,11,3,10,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447349 : Forces 13 101 17 [1,4,16,7,12,11,3,10,0,9,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step447350 : Forces 13 101 17 [1,4,0,7,12,11,3,10,16,9,6,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step439722 : Forces 13 101 16 [1,4,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step447348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421106 : Forces 13 101 15 [1,4,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step439722
  decide +kernel

theorem step382156 : Forces 13 101 14 [1,4,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step421106
  decide +kernel

theorem step310738 : Forces 13 101 13 [1,4,0,7,12,11,3,10,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step382156
  decide +kernel

theorem step447351 : Forces 13 101 17 [1,4,0,7,0,11,3,10,12,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447352 : Forces 13 101 17 [1,4,16,7,0,11,3,10,12,9,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step447353 : Forces 13 101 17 [1,4,0,7,16,11,3,10,12,9,6,2] [] Required := by
  refine collision 4 6 8 11 27 ?_
  decide +kernel

theorem step439723 : Forces 13 101 16 [1,4,0,7,0,11,3,10,12,9,6,2] [] Required := by
  refine splitGap ?_ step447351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447352⟩, True.intro⟩, step447353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421107 : Forces 13 101 15 [1,4,0,7,0,11,3,10,12,9,6,2] [] Required := by
  refine advance 9 11 ?_ step439723
  decide +kernel

theorem step382157 : Forces 13 101 14 [1,4,0,7,0,11,3,10,12,9,6,2] [] Required := by
  refine advance 5 7 ?_ step421107
  decide +kernel

theorem step310739 : Forces 13 101 13 [1,4,0,7,0,11,3,10,12,9,6,2] [] Required := by
  refine advance 6 8 ?_ step382157
  decide +kernel

theorem step217735 : Forces 13 101 12 [1,4,0,7,0,11,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step310736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310737⟩, True.intro⟩, step310738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217736 : Forces 13 101 12 [1,4,0,7,0,0,3,10,11,9,6,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step140253 : Forces 13 101 11 [1,4,0,7,0,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step217732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217733⟩, True.intro⟩, step217734⟩, step217735⟩, True.intro⟩, True.intro⟩, step217736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217737 : Forces 13 101 12 [1,4,0,7,0,0,3,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217738 : Forces 13 101 12 [1,4,11,7,0,0,3,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310740 : Forces 13 101 13 [1,4,0,7,11,0,3,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310741 : Forces 13 101 13 [1,4,12,7,11,0,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310742 : Forces 13 101 13 [1,4,0,7,11,12,3,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310743 : Forces 13 101 13 [1,4,0,7,11,0,3,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217739 : Forces 13 101 12 [1,4,0,7,11,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step310740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310741⟩, True.intro⟩, True.intro⟩, step310742⟩, True.intro⟩, step310743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310744 : Forces 13 101 13 [1,4,0,7,0,11,3,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310745 : Forces 13 101 13 [1,4,12,7,0,11,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310746 : Forces 13 101 13 [1,4,0,7,12,11,3,0,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step310747 : Forces 13 101 13 [1,4,0,7,0,11,3,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217740 : Forces 13 101 12 [1,4,0,7,0,11,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step310744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310745⟩, True.intro⟩, step310746⟩, True.intro⟩, True.intro⟩, step310747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217741 : Forces 13 101 12 [1,4,0,7,0,0,3,11,10,9,6,2] [] Required := by
  refine priced 5000 [(326,p 0x9a239482c518828c2),(109,p 0x9a239482c418820c2),(217,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step140254 : Forces 13 101 11 [1,4,0,7,0,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step217737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217738⟩, True.intro⟩, step217739⟩, step217740⟩, True.intro⟩, step217741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79746 : Forces 13 101 10 [1,4,0,7,0,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step140249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140250⟩, True.intro⟩, step140251⟩, step140252⟩, True.intro⟩, step140253⟩, step140254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79747 : Forces 13 101 10 [1,4,0,0,7,0,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
