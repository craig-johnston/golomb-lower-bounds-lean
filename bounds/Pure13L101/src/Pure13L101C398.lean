import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59422 : Forces 13 101 10 [1,5,0,0,0,8,2,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step59423 : Forces 13 101 10 [1,5,9,0,0,8,2,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x154d12107162108),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step179479 : Forces 13 101 12 [1,5,0,9,0,8,2,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step267358 : Forces 13 101 13 [1,5,11,9,0,8,2,0,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step267359 : Forces 13 101 13 [1,5,11,9,12,8,2,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step267360 : Forces 13 101 13 [1,5,11,9,0,8,2,12,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0xcae4a5025271e2948),(1,p 0xca64a5025271e2948)] ?_
  decide +kernel

theorem step356974 : Forces 13 101 14 [1,5,11,9,0,8,2,0,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356975 : Forces 13 101 14 [1,5,11,9,13,8,2,0,12,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step356976 : Forces 13 101 14 [1,5,11,9,0,8,2,13,12,0,4,3] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step356977 : Forces 13 101 14 [1,5,11,9,0,8,2,0,12,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267361 : Forces 13 101 13 [1,5,11,9,0,8,2,0,12,0,4,3] [] Required := by
  refine splitGap ?_ step356974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356975⟩, True.intro⟩, True.intro⟩, step356976⟩, True.intro⟩, step356977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267362 : Forces 13 101 13 [1,5,11,9,0,8,2,0,0,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step179480 : Forces 13 101 12 [1,5,11,9,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step267358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267359⟩, True.intro⟩, True.intro⟩, step267360⟩, step267361⟩, step267362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267363 : Forces 13 101 13 [1,5,0,9,11,8,2,0,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step267364 : Forces 13 101 13 [1,5,12,9,11,8,2,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step356978 : Forces 13 101 14 [1,5,0,9,11,8,2,12,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356979 : Forces 13 101 14 [1,5,13,9,11,8,2,12,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step433769 : Forces 13 101 16 [1,5,0,9,11,8,2,12,13,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433770 : Forces 13 101 16 [1,5,15,9,11,8,2,12,13,0,4,3] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step433771 : Forces 13 101 16 [1,5,0,9,11,8,2,12,13,15,4,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step407898 : Forces 13 101 15 [1,5,0,9,11,8,2,12,13,0,4,3] [] Required := by
  refine splitGap ?_ step433769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356980 : Forces 13 101 14 [1,5,0,9,11,8,2,12,13,0,4,3] [] Required := by
  refine advance 6 8 ?_ step407898
  decide +kernel

theorem step356981 : Forces 13 101 14 [1,5,0,9,11,8,2,12,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267365 : Forces 13 101 13 [1,5,0,9,11,8,2,12,0,0,4,3] [] Required := by
  refine splitGap ?_ step356978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356980⟩, step356981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356982 : Forces 13 101 14 [1,5,0,9,11,8,2,0,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356983 : Forces 13 101 14 [1,5,13,9,11,8,2,0,12,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step407899 : Forces 13 101 15 [1,5,0,9,11,8,2,13,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407900 : Forces 13 101 15 [1,5,14,9,11,8,2,13,12,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step407901 : Forces 13 101 15 [1,5,0,9,11,8,2,13,12,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356984 : Forces 13 101 14 [1,5,0,9,11,8,2,13,12,0,4,3] [] Required := by
  refine splitGap ?_ step407899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356985 : Forces 13 101 14 [1,5,0,9,11,8,2,0,12,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267366 : Forces 13 101 13 [1,5,0,9,11,8,2,0,12,0,4,3] [] Required := by
  refine splitGap ?_ step356982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356984⟩, True.intro⟩, step356985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267367 : Forces 13 101 13 [1,5,0,9,11,8,2,0,0,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179481 : Forces 13 101 12 [1,5,0,9,11,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step267363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267365⟩, step267366⟩, step267367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267368 : Forces 13 101 13 [1,5,0,9,0,8,2,11,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step267369 : Forces 13 101 13 [1,5,12,9,0,8,2,11,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step267370 : Forces 13 101 13 [1,5,0,9,12,8,2,11,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407902 : Forces 13 101 15 [1,5,0,9,0,8,2,11,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407903 : Forces 13 101 15 [1,5,14,9,0,8,2,11,12,0,4,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step407904 : Forces 13 101 15 [1,5,0,9,14,8,2,11,12,0,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step407905 : Forces 13 101 15 [1,5,0,9,0,8,2,11,12,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step356986 : Forces 13 101 14 [1,5,0,9,0,8,2,11,12,0,4,3] [] Required := by
  refine splitGap ?_ step407902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407903⟩, True.intro⟩, step407904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267371 : Forces 13 101 13 [1,5,0,9,0,8,2,11,12,0,4,3] [] Required := by
  refine advance 6 8 ?_ step356986
  decide +kernel

theorem step267372 : Forces 13 101 13 [1,5,0,9,0,8,2,11,0,12,4,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step179482 : Forces 13 101 12 [1,5,0,9,0,8,2,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step267368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267369⟩, True.intro⟩, step267370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267371⟩, step267372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267373 : Forces 13 101 13 [1,5,0,9,0,8,2,0,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step356987 : Forces 13 101 14 [1,5,12,9,0,8,2,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356988 : Forces 13 101 14 [1,5,12,9,13,8,2,0,11,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step356989 : Forces 13 101 14 [1,5,12,9,0,8,2,13,11,0,4,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step356990 : Forces 13 101 14 [1,5,12,9,0,8,2,0,11,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step267374 : Forces 13 101 13 [1,5,12,9,0,8,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step356987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356988⟩, True.intro⟩, True.intro⟩, step356989⟩, True.intro⟩, step356990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356991 : Forces 13 101 14 [1,5,0,9,12,8,2,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356992 : Forces 13 101 14 [1,5,13,9,12,8,2,0,11,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step407906 : Forces 13 101 15 [1,5,0,9,12,8,2,13,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407907 : Forces 13 101 15 [1,5,14,9,12,8,2,13,11,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step407908 : Forces 13 101 15 [1,5,0,9,12,8,2,13,11,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step356993 : Forces 13 101 14 [1,5,0,9,12,8,2,13,11,0,4,3] [] Required := by
  refine splitGap ?_ step407906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356994 : Forces 13 101 14 [1,5,0,9,12,8,2,0,11,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267375 : Forces 13 101 13 [1,5,0,9,12,8,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step356991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356993⟩, True.intro⟩, step356994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356995 : Forces 13 101 14 [1,5,0,9,0,8,2,12,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356996 : Forces 13 101 14 [1,5,13,9,0,8,2,12,11,0,4,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step356997 : Forces 13 101 14 [1,5,0,9,13,8,2,12,11,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step433772 : Forces 13 101 16 [1,5,0,9,0,8,2,12,11,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433773 : Forces 13 101 16 [1,5,15,9,0,8,2,12,11,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433774 : Forces 13 101 16 [1,5,0,9,15,8,2,12,11,13,4,3] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step407909 : Forces 13 101 15 [1,5,0,9,0,8,2,12,11,13,4,3] [] Required := by
  refine splitGap ?_ step433772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433773⟩, True.intro⟩, step433774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356998 : Forces 13 101 14 [1,5,0,9,0,8,2,12,11,13,4,3] [] Required := by
  refine advance 6 8 ?_ step407909
  decide +kernel

theorem step267376 : Forces 13 101 13 [1,5,0,9,0,8,2,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step356995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356996⟩, True.intro⟩, step356997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356999 : Forces 13 101 14 [1,5,0,9,0,8,2,0,11,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step357000 : Forces 13 101 14 [1,5,13,9,0,8,2,0,11,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step357001 : Forces 13 101 14 [1,5,0,9,13,8,2,0,11,12,4,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step357002 : Forces 13 101 14 [1,5,0,9,0,8,2,13,11,12,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step267377 : Forces 13 101 13 [1,5,0,9,0,8,2,0,11,12,4,3] [] Required := by
  refine splitGap ?_ step356999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357000⟩, True.intro⟩, step357001⟩, True.intro⟩, True.intro⟩, step357002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179483 : Forces 13 101 12 [1,5,0,9,0,8,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step267373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267374⟩, True.intro⟩, step267375⟩, True.intro⟩, True.intro⟩, step267376⟩, True.intro⟩, step267377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267378 : Forces 13 101 13 [1,5,0,9,0,8,2,0,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step267379 : Forces 13 101 13 [1,5,12,9,0,8,2,0,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357003 : Forces 13 101 14 [1,5,0,9,12,8,2,0,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step357004 : Forces 13 101 14 [1,5,13,9,12,8,2,0,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357005 : Forces 13 101 14 [1,5,0,9,12,8,2,13,0,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step357006 : Forces 13 101 14 [1,5,0,9,12,8,2,0,13,11,4,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step267380 : Forces 13 101 13 [1,5,0,9,12,8,2,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step357003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357005⟩, step357006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267381 : Forces 13 101 13 [1,5,0,9,0,8,2,12,0,11,4,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step357007 : Forces 13 101 14 [1,5,0,9,0,8,2,0,12,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step357008 : Forces 13 101 14 [1,5,13,9,0,8,2,0,12,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357009 : Forces 13 101 14 [1,5,0,9,13,8,2,0,12,11,4,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step357010 : Forces 13 101 14 [1,5,0,9,0,8,2,13,12,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step267382 : Forces 13 101 13 [1,5,0,9,0,8,2,0,12,11,4,3] [] Required := by
  refine splitGap ?_ step357007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357008⟩, True.intro⟩, step357009⟩, True.intro⟩, True.intro⟩, step357010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179484 : Forces 13 101 12 [1,5,0,9,0,8,2,0,0,11,4,3] [] Required := by
  refine splitGap ?_ step267378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267379⟩, True.intro⟩, step267380⟩, True.intro⟩, True.intro⟩, step267381⟩, step267382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111848 : Forces 13 101 11 [1,5,0,9,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step179479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179480⟩, True.intro⟩, step179481⟩, True.intro⟩, True.intro⟩, step179482⟩, step179483⟩, step179484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59424 : Forces 13 101 10 [1,5,0,9,0,8,2,0,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step111848
  decide +kernel

theorem step179485 : Forces 13 101 12 [1,5,0,0,9,8,2,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step179486 : Forces 13 101 12 [1,5,11,0,9,8,2,0,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step267383 : Forces 13 101 13 [1,5,0,11,9,8,2,0,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step267384 : Forces 13 101 13 [1,5,12,11,9,8,2,0,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step357011 : Forces 13 101 14 [1,5,0,11,9,8,2,12,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357012 : Forces 13 101 14 [1,5,13,11,9,8,2,12,0,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step433775 : Forces 13 101 16 [1,5,0,11,9,8,2,12,13,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433776 : Forces 13 101 16 [1,5,15,11,9,8,2,12,13,0,4,3] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step433777 : Forces 13 101 16 [1,5,0,11,9,8,2,12,13,15,4,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step407910 : Forces 13 101 15 [1,5,0,11,9,8,2,12,13,0,4,3] [] Required := by
  refine splitGap ?_ step433775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357013 : Forces 13 101 14 [1,5,0,11,9,8,2,12,13,0,4,3] [] Required := by
  refine advance 6 8 ?_ step407910
  decide +kernel

theorem step357014 : Forces 13 101 14 [1,5,0,11,9,8,2,12,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267385 : Forces 13 101 13 [1,5,0,11,9,8,2,12,0,0,4,3] [] Required := by
  refine splitGap ?_ step357011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357013⟩, step357014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357015 : Forces 13 101 14 [1,5,0,11,9,8,2,0,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step357016 : Forces 13 101 14 [1,5,13,11,9,8,2,0,12,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step407911 : Forces 13 101 15 [1,5,0,11,9,8,2,13,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407912 : Forces 13 101 15 [1,5,14,11,9,8,2,13,12,0,4,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step407913 : Forces 13 101 15 [1,5,0,11,9,8,2,13,12,14,4,3] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step357017 : Forces 13 101 14 [1,5,0,11,9,8,2,13,12,0,4,3] [] Required := by
  refine splitGap ?_ step407911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357018 : Forces 13 101 14 [1,5,0,11,9,8,2,0,12,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267386 : Forces 13 101 13 [1,5,0,11,9,8,2,0,12,0,4,3] [] Required := by
  refine splitGap ?_ step357015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357017⟩, True.intro⟩, step357018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267387 : Forces 13 101 13 [1,5,0,11,9,8,2,0,0,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step179487 : Forces 13 101 12 [1,5,0,11,9,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step267383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267385⟩, step267386⟩, step267387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179488 : Forces 13 101 12 [1,5,0,0,9,8,2,11,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step267388 : Forces 13 101 13 [1,5,0,0,9,8,2,0,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step267389 : Forces 13 101 13 [1,5,12,0,9,8,2,0,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step357019 : Forces 13 101 14 [1,5,0,12,9,8,2,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step357020 : Forces 13 101 14 [1,5,13,12,9,8,2,0,11,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step407914 : Forces 13 101 15 [1,5,0,12,9,8,2,13,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407915 : Forces 13 101 15 [1,5,14,12,9,8,2,13,11,0,4,3] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step407916 : Forces 13 101 15 [1,5,0,12,9,8,2,13,11,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step357021 : Forces 13 101 14 [1,5,0,12,9,8,2,13,11,0,4,3] [] Required := by
  refine splitGap ?_ step407914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357022 : Forces 13 101 14 [1,5,0,12,9,8,2,0,11,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step267390 : Forces 13 101 13 [1,5,0,12,9,8,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step357019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357021⟩, True.intro⟩, step357022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357023 : Forces 13 101 14 [1,5,0,0,9,8,2,12,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step357024 : Forces 13 101 14 [1,5,13,0,9,8,2,12,11,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step357025 : Forces 13 101 14 [1,5,0,13,9,8,2,12,11,0,4,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step357026 : Forces 13 101 14 [1,5,0,0,9,8,2,12,11,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step267391 : Forces 13 101 13 [1,5,0,0,9,8,2,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step357023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357024⟩, step357025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267392 : Forces 13 101 13 [1,5,0,0,9,8,2,0,11,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step179489 : Forces 13 101 12 [1,5,0,0,9,8,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step267388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267389⟩, step267390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267391⟩, True.intro⟩, step267392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179490 : Forces 13 101 12 [1,5,0,0,9,8,2,0,0,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x4d121071218c6),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step111849 : Forces 13 101 11 [1,5,0,0,9,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step179485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179486⟩, step179487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179488⟩, step179489⟩, step179490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59425 : Forces 13 101 10 [1,5,0,0,9,8,2,0,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step111849
  decide +kernel

theorem step59426 : Forces 13 101 10 [1,5,0,0,0,8,2,9,0,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step179491 : Forces 13 101 12 [1,5,0,0,0,8,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step267393 : Forces 13 101 13 [1,5,11,0,0,8,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step357027 : Forces 13 101 14 [1,5,11,12,0,8,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step357028 : Forces 13 101 14 [1,5,11,12,13,8,2,0,9,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step357029 : Forces 13 101 14 [1,5,11,12,0,8,2,13,9,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357030 : Forces 13 101 14 [1,5,11,12,0,8,2,0,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step267394 : Forces 13 101 13 [1,5,11,12,0,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step357027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357028⟩, True.intro⟩, True.intro⟩, step357029⟩, True.intro⟩, step357030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357031 : Forces 13 101 14 [1,5,11,0,12,8,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407917 : Forces 13 101 15 [1,5,11,13,12,8,2,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407918 : Forces 13 101 15 [1,5,11,13,12,8,2,14,9,0,4,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step407919 : Forces 13 101 15 [1,5,11,13,12,8,2,0,9,14,4,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step357032 : Forces 13 101 14 [1,5,11,13,12,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407918⟩, True.intro⟩, step407919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357033 : Forces 13 101 14 [1,5,11,0,12,8,2,13,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step357034 : Forces 13 101 14 [1,5,11,0,12,8,2,0,9,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267395 : Forces 13 101 13 [1,5,11,0,12,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step357031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357033⟩, True.intro⟩, step357034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267396 : Forces 13 101 13 [1,5,11,0,0,8,2,12,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step267397 : Forces 13 101 13 [1,5,11,0,0,8,2,0,9,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step179492 : Forces 13 101 12 [1,5,11,0,0,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267394⟩, step267395⟩, True.intro⟩, True.intro⟩, step267396⟩, True.intro⟩, step267397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267398 : Forces 13 101 13 [1,5,0,11,0,8,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step357035 : Forces 13 101 14 [1,5,12,11,0,8,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step357036 : Forces 13 101 14 [1,5,12,11,13,8,2,0,9,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step357037 : Forces 13 101 14 [1,5,12,11,0,8,2,13,9,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357038 : Forces 13 101 14 [1,5,12,11,0,8,2,0,9,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step267399 : Forces 13 101 13 [1,5,12,11,0,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step357035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357036⟩, True.intro⟩, True.intro⟩, step357037⟩, True.intro⟩, step357038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357039 : Forces 13 101 14 [1,5,0,11,12,8,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407920 : Forces 13 101 15 [1,5,13,11,12,8,2,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407921 : Forces 13 101 15 [1,5,13,11,12,8,2,14,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step407922 : Forces 13 101 15 [1,5,13,11,12,8,2,0,9,14,4,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step357040 : Forces 13 101 14 [1,5,13,11,12,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407921⟩, True.intro⟩, step407922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357041 : Forces 13 101 14 [1,5,0,11,12,8,2,13,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step357042 : Forces 13 101 14 [1,5,0,11,12,8,2,0,9,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267400 : Forces 13 101 13 [1,5,0,11,12,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step357039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357041⟩, True.intro⟩, step357042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357043 : Forces 13 101 14 [1,5,0,11,0,8,2,12,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step433778 : Forces 13 101 16 [1,5,13,11,0,8,2,12,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step433779 : Forces 13 101 16 [1,5,13,11,15,8,2,12,9,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step433780 : Forces 13 101 16 [1,5,13,11,0,8,2,12,9,15,4,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step407923 : Forces 13 101 15 [1,5,13,11,0,8,2,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step433778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357044 : Forces 13 101 14 [1,5,13,11,0,8,2,12,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step407923
  decide +kernel

theorem step357045 : Forces 13 101 14 [1,5,0,11,13,8,2,12,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step357046 : Forces 13 101 14 [1,5,0,11,0,8,2,12,9,13,4,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step267401 : Forces 13 101 13 [1,5,0,11,0,8,2,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step357043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357044⟩, True.intro⟩, step357045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357047 : Forces 13 101 14 [1,5,0,11,0,8,2,0,9,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step357048 : Forces 13 101 14 [1,5,13,11,0,8,2,0,9,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step357049 : Forces 13 101 14 [1,5,0,11,13,8,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step357050 : Forces 13 101 14 [1,5,0,11,0,8,2,13,9,12,4,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step267402 : Forces 13 101 13 [1,5,0,11,0,8,2,0,9,12,4,3] [] Required := by
  refine splitGap ?_ step357047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357048⟩, True.intro⟩, step357049⟩, True.intro⟩, True.intro⟩, step357050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179493 : Forces 13 101 12 [1,5,0,11,0,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267399⟩, True.intro⟩, step267400⟩, True.intro⟩, True.intro⟩, step267401⟩, True.intro⟩, step267402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267403 : Forces 13 101 13 [1,5,0,0,11,8,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step357051 : Forces 13 101 14 [1,5,12,0,11,8,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407924 : Forces 13 101 15 [1,5,12,13,11,8,2,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407925 : Forces 13 101 15 [1,5,12,13,11,8,2,14,9,0,4,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step407926 : Forces 13 101 15 [1,5,12,13,11,8,2,0,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step357052 : Forces 13 101 14 [1,5,12,13,11,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407925⟩, True.intro⟩, step407926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407927 : Forces 13 101 15 [1,5,12,0,11,8,2,13,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407928 : Forces 13 101 15 [1,5,12,14,11,8,2,13,9,0,4,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step407929 : Forces 13 101 15 [1,5,12,0,11,8,2,13,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step357053 : Forces 13 101 14 [1,5,12,0,11,8,2,13,9,0,4,3] [] Required := by
  refine splitGap ?_ step407927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357054 : Forces 13 101 14 [1,5,12,0,11,8,2,0,9,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step267404 : Forces 13 101 13 [1,5,12,0,11,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step357051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357053⟩, True.intro⟩, step357054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357055 : Forces 13 101 14 [1,5,0,12,11,8,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step357056 : Forces 13 101 14 [1,5,13,12,11,8,2,0,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357057 : Forces 13 101 14 [1,5,0,12,11,8,2,13,9,0,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step407930 : Forces 13 101 15 [1,5,0,12,11,8,2,0,9,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407931 : Forces 13 101 15 [1,5,14,12,11,8,2,0,9,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step407932 : Forces 13 101 15 [1,5,0,12,11,8,2,14,9,13,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step357058 : Forces 13 101 14 [1,5,0,12,11,8,2,0,9,13,4,3] [] Required := by
  refine splitGap ?_ step407930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267405 : Forces 13 101 13 [1,5,0,12,11,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step357055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357057⟩, True.intro⟩, step357058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267406 : Forces 13 101 13 [1,5,0,0,11,8,2,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step267407 : Forces 13 101 13 [1,5,0,0,11,8,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179494 : Forces 13 101 12 [1,5,0,0,11,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267404⟩, step267405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267406⟩, True.intro⟩, step267407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267408 : Forces 13 101 13 [1,5,0,0,0,8,2,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step267409 : Forces 13 101 13 [1,5,12,0,0,8,2,11,9,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x192d491e58841842082102),(1,p 0x64a5247962106),(1,p 0x162108)] ?_
  decide +kernel

theorem step407933 : Forces 13 101 15 [1,5,0,12,0,8,2,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407934 : Forces 13 101 15 [1,5,14,12,0,8,2,11,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step407935 : Forces 13 101 15 [1,5,0,12,14,8,2,11,9,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step407936 : Forces 13 101 15 [1,5,0,12,0,8,2,11,9,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step357059 : Forces 13 101 14 [1,5,0,12,0,8,2,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step407933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407934⟩, True.intro⟩, step407935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267410 : Forces 13 101 13 [1,5,0,12,0,8,2,11,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step357059
  decide +kernel

theorem step267411 : Forces 13 101 13 [1,5,0,0,12,8,2,11,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step267412 : Forces 13 101 13 [1,5,0,0,0,8,2,11,9,12,4,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step179495 : Forces 13 101 12 [1,5,0,0,0,8,2,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step267408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267409⟩, step267410⟩, step267411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267413 : Forces 13 101 13 [1,5,0,0,0,8,2,0,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step267414 : Forces 13 101 13 [1,5,12,0,0,8,2,0,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357060 : Forces 13 101 14 [1,5,0,12,0,8,2,0,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step357061 : Forces 13 101 14 [1,5,13,12,0,8,2,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step407937 : Forces 13 101 15 [1,5,0,12,13,8,2,0,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407938 : Forces 13 101 15 [1,5,14,12,13,8,2,0,9,11,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step407939 : Forces 13 101 15 [1,5,0,12,13,8,2,14,9,11,4,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step357062 : Forces 13 101 14 [1,5,0,12,13,8,2,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step407937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357063 : Forces 13 101 14 [1,5,0,12,0,8,2,13,9,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step267415 : Forces 13 101 13 [1,5,0,12,0,8,2,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step357060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357061⟩, True.intro⟩, step357062⟩, True.intro⟩, True.intro⟩, step357063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267416 : Forces 13 101 13 [1,5,0,0,12,8,2,0,9,11,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step267417 : Forces 13 101 13 [1,5,0,0,0,8,2,12,9,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step179496 : Forces 13 101 12 [1,5,0,0,0,8,2,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step267413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267414⟩, step267415⟩, step267416⟩, True.intro⟩, True.intro⟩, step267417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111850 : Forces 13 101 11 [1,5,0,0,0,8,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179492⟩, step179493⟩, step179494⟩, True.intro⟩, True.intro⟩, step179495⟩, True.intro⟩, step179496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59427 : Forces 13 101 10 [1,5,0,0,0,8,2,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step111850
  decide +kernel

theorem step59428 : Forces 13 101 10 [1,5,0,0,0,8,2,0,0,9,4,3] [] Required := by
  refine priced 2 [(1,p 0x1344841c59218c6),(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step27569 : Forces 13 101 9 [1,5,0,0,0,8,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step59422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59423⟩, step59424⟩, step59425⟩, True.intro⟩, True.intro⟩, step59426⟩, step59427⟩, step59428⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
