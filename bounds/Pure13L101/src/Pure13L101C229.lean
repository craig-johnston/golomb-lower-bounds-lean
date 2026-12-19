import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step55703 : Forces 13 101 10 [1,5,0,2,0,8,0,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55704 : Forces 13 101 10 [1,5,9,2,0,8,0,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step55705 : Forces 13 101 10 [1,5,0,2,9,8,0,0,0,0,3,4] [] Required := by
  refine priced 40 [(2,p 0x32cb2a92730839441c834618830c2),(1,p 0x32cae990730739439c82c518828c2),(1,p 0x32ca6890730739439c82c418820c2),(1,p 0x2e9a239ce),(4,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step107488 : Forces 13 101 11 [1,5,0,2,0,8,9,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step107489 : Forces 13 101 11 [1,5,10,2,0,8,9,0,0,0,3,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step107490 : Forces 13 101 11 [1,5,0,2,10,8,9,0,0,0,3,4] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step173702 : Forces 13 101 12 [1,5,0,2,0,8,9,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173703 : Forces 13 101 12 [1,5,11,2,0,8,9,10,0,0,3,4] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step173704 : Forces 13 101 12 [1,5,0,2,11,8,9,10,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261977 : Forces 13 101 13 [1,5,0,2,0,8,9,10,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261978 : Forces 13 101 13 [1,5,12,2,0,8,9,10,11,0,3,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step352989 : Forces 13 101 14 [1,5,0,2,12,8,9,10,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352990 : Forces 13 101 14 [1,5,13,2,12,8,9,10,11,0,3,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step352991 : Forces 13 101 14 [1,5,0,2,12,8,9,10,11,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step261979 : Forces 13 101 13 [1,5,0,2,12,8,9,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step352989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261980 : Forces 13 101 13 [1,5,0,2,0,8,9,10,11,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173705 : Forces 13 101 12 [1,5,0,2,0,8,9,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step261977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261978⟩, True.intro⟩, step261979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261981 : Forces 13 101 13 [1,5,0,2,0,8,9,10,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261982 : Forces 13 101 13 [1,5,12,2,0,8,9,10,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step261983 : Forces 13 101 13 [1,5,0,2,12,8,9,10,0,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step352992 : Forces 13 101 14 [1,5,0,2,0,8,9,10,12,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step352993 : Forces 13 101 14 [1,5,13,2,0,8,9,10,12,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step352994 : Forces 13 101 14 [1,5,0,2,13,8,9,10,12,11,3,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step261984 : Forces 13 101 13 [1,5,0,2,0,8,9,10,12,11,3,4] [] Required := by
  refine splitGap ?_ step352992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352993⟩, True.intro⟩, step352994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173706 : Forces 13 101 12 [1,5,0,2,0,8,9,10,0,11,3,4] [] Required := by
  refine splitGap ?_ step261981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261982⟩, True.intro⟩, step261983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107491 : Forces 13 101 11 [1,5,0,2,0,8,9,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step173702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173703⟩, True.intro⟩, step173704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173705⟩, step173706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173707 : Forces 13 101 12 [1,5,0,2,0,8,9,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173708 : Forces 13 101 12 [1,5,11,2,0,8,9,0,10,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step261985 : Forces 13 101 13 [1,5,0,2,11,8,9,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261986 : Forces 13 101 13 [1,5,12,2,11,8,9,0,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step261987 : Forces 13 101 13 [1,5,0,2,11,8,9,12,10,0,3,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step261988 : Forces 13 101 13 [1,5,0,2,11,8,9,0,10,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step173709 : Forces 13 101 12 [1,5,0,2,11,8,9,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step261985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261987⟩, True.intro⟩, step261988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261989 : Forces 13 101 13 [1,5,0,2,0,8,9,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261990 : Forces 13 101 13 [1,5,12,2,0,8,9,11,10,0,3,4] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step261991 : Forces 13 101 13 [1,5,0,2,12,8,9,11,10,0,3,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step352995 : Forces 13 101 14 [1,5,0,2,0,8,9,11,10,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step352996 : Forces 13 101 14 [1,5,13,2,0,8,9,11,10,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step352997 : Forces 13 101 14 [1,5,0,2,13,8,9,11,10,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step261992 : Forces 13 101 13 [1,5,0,2,0,8,9,11,10,12,3,4] [] Required := by
  refine splitGap ?_ step352995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352996⟩, True.intro⟩, step352997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173710 : Forces 13 101 12 [1,5,0,2,0,8,9,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step261989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261990⟩, True.intro⟩, step261991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261993 : Forces 13 101 13 [1,5,0,2,0,8,9,0,10,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step261994 : Forces 13 101 13 [1,5,12,2,0,8,9,0,10,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step261995 : Forces 13 101 13 [1,5,0,2,12,8,9,0,10,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step261996 : Forces 13 101 13 [1,5,0,2,0,8,9,12,10,11,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step173711 : Forces 13 101 12 [1,5,0,2,0,8,9,0,10,11,3,4] [] Required := by
  refine splitGap ?_ step261993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261994⟩, True.intro⟩, step261995⟩, True.intro⟩, True.intro⟩, step261996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107492 : Forces 13 101 11 [1,5,0,2,0,8,9,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step173707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173708⟩, True.intro⟩, step173709⟩, True.intro⟩, True.intro⟩, step173710⟩, True.intro⟩, step173711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107493 : Forces 13 101 11 [1,5,0,2,0,8,9,0,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55706 : Forces 13 101 10 [1,5,0,2,0,8,9,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step107488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107489⟩, True.intro⟩, step107490⟩, True.intro⟩, True.intro⟩, step107491⟩, step107492⟩, step107493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107494 : Forces 13 101 11 [1,5,0,2,0,8,0,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107495 : Forces 13 101 11 [1,5,10,2,0,8,0,9,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step107496 : Forces 13 101 11 [1,5,0,2,10,8,0,9,0,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step173712 : Forces 13 101 12 [1,5,0,2,0,8,10,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step173713 : Forces 13 101 12 [1,5,11,2,0,8,10,9,0,0,3,4] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step173714 : Forces 13 101 12 [1,5,0,2,11,8,10,9,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261997 : Forces 13 101 13 [1,5,0,2,0,8,10,9,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261998 : Forces 13 101 13 [1,5,12,2,0,8,10,9,11,0,3,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step261999 : Forces 13 101 13 [1,5,0,2,12,8,10,9,11,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262000 : Forces 13 101 13 [1,5,0,2,0,8,10,9,11,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step173715 : Forces 13 101 12 [1,5,0,2,0,8,10,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step261997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261998⟩, True.intro⟩, step261999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173716 : Forces 13 101 12 [1,5,0,2,0,8,10,9,0,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step107497 : Forces 13 101 11 [1,5,0,2,0,8,10,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step173712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173713⟩, True.intro⟩, step173714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173715⟩, step173716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173717 : Forces 13 101 12 [1,5,0,2,0,8,0,9,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173718 : Forces 13 101 12 [1,5,11,2,0,8,0,9,10,0,3,4] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step173719 : Forces 13 101 12 [1,5,0,2,11,8,0,9,10,0,3,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step173720 : Forces 13 101 12 [1,5,0,2,0,8,11,9,10,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step173721 : Forces 13 101 12 [1,5,0,2,0,8,0,9,10,11,3,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107498 : Forces 13 101 11 [1,5,0,2,0,8,0,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step173717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173718⟩, True.intro⟩, step173719⟩, True.intro⟩, step173720⟩, True.intro⟩, True.intro⟩, step173721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173722 : Forces 13 101 12 [1,5,0,2,0,8,0,9,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173723 : Forces 13 101 12 [1,5,11,2,0,8,0,9,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step173724 : Forces 13 101 12 [1,5,0,2,11,8,0,9,0,10,3,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262001 : Forces 13 101 13 [1,5,0,2,0,8,11,9,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262002 : Forces 13 101 13 [1,5,12,2,0,8,11,9,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262003 : Forces 13 101 13 [1,5,0,2,12,8,11,9,0,10,3,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step405892 : Forces 13 101 15 [1,5,0,2,0,8,11,9,12,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405893 : Forces 13 101 15 [1,5,14,2,0,8,11,9,12,10,3,4] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step405894 : Forces 13 101 15 [1,5,0,2,14,8,11,9,12,10,3,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step352998 : Forces 13 101 14 [1,5,0,2,0,8,11,9,12,10,3,4] [] Required := by
  refine splitGap ?_ step405892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405893⟩, True.intro⟩, step405894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262004 : Forces 13 101 13 [1,5,0,2,0,8,11,9,12,10,3,4] [] Required := by
  refine advance 9 11 ?_ step352998
  decide +kernel

theorem step173725 : Forces 13 101 12 [1,5,0,2,0,8,11,9,0,10,3,4] [] Required := by
  refine splitGap ?_ step262001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262002⟩, True.intro⟩, step262003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173726 : Forces 13 101 12 [1,5,0,2,0,8,0,9,11,10,3,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107499 : Forces 13 101 11 [1,5,0,2,0,8,0,9,0,10,3,4] [] Required := by
  refine splitGap ?_ step173722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173723⟩, True.intro⟩, step173724⟩, True.intro⟩, step173725⟩, True.intro⟩, step173726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55707 : Forces 13 101 10 [1,5,0,2,0,8,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step107494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107495⟩, True.intro⟩, step107496⟩, True.intro⟩, step107497⟩, True.intro⟩, step107498⟩, step107499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107500 : Forces 13 101 11 [1,5,0,2,0,8,0,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107501 : Forces 13 101 11 [1,5,10,2,0,8,0,0,9,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step173727 : Forces 13 101 12 [1,5,0,2,10,8,0,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step173728 : Forces 13 101 12 [1,5,11,2,10,8,0,0,9,0,3,4] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step352999 : Forces 13 101 14 [1,5,0,2,10,8,11,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353000 : Forces 13 101 14 [1,5,13,2,10,8,11,0,9,0,3,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step405895 : Forces 13 101 15 [1,5,0,2,10,8,11,13,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405896 : Forces 13 101 15 [1,5,14,2,10,8,11,13,9,0,3,4] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step432970 : Forces 13 101 16 [1,5,0,2,10,8,11,13,9,14,3,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step432971 : Forces 13 101 16 [1,5,15,2,10,8,11,13,9,14,3,4] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step405897 : Forces 13 101 15 [1,5,0,2,10,8,11,13,9,14,3,4] [] Required := by
  refine splitGap ?_ step432970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353001 : Forces 13 101 14 [1,5,0,2,10,8,11,13,9,0,3,4] [] Required := by
  refine splitGap ?_ step405895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353002 : Forces 13 101 14 [1,5,0,2,10,8,11,0,9,13,3,4] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step262005 : Forces 13 101 13 [1,5,0,2,10,8,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step352999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353001⟩, True.intro⟩, step353002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173729 : Forces 13 101 12 [1,5,0,2,10,8,11,0,9,0,3,4] [] Required := by
  refine advance 3 5 ?_ step262005
  decide +kernel

theorem step173730 : Forces 13 101 12 [1,5,0,2,10,8,0,11,9,0,3,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step173731 : Forces 13 101 12 [1,5,0,2,10,8,0,0,9,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step107502 : Forces 13 101 11 [1,5,0,2,10,8,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step173727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173729⟩, step173730⟩, True.intro⟩, step173731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173732 : Forces 13 101 12 [1,5,0,2,0,8,10,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step173733 : Forces 13 101 12 [1,5,11,2,0,8,10,0,9,0,3,4] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step262006 : Forces 13 101 13 [1,5,0,2,11,8,10,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262007 : Forces 13 101 13 [1,5,12,2,11,8,10,0,9,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step262008 : Forces 13 101 13 [1,5,0,2,11,8,10,12,9,0,3,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step262009 : Forces 13 101 13 [1,5,0,2,11,8,10,0,9,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step173734 : Forces 13 101 12 [1,5,0,2,11,8,10,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step262006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262008⟩, True.intro⟩, step262009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262010 : Forces 13 101 13 [1,5,0,2,0,8,10,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262011 : Forces 13 101 13 [1,5,12,2,0,8,10,11,9,0,3,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step262012 : Forces 13 101 13 [1,5,0,2,12,8,10,11,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262013 : Forces 13 101 13 [1,5,0,2,0,8,10,11,9,12,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step173735 : Forces 13 101 12 [1,5,0,2,0,8,10,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step262010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262011⟩, True.intro⟩, step262012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173736 : Forces 13 101 12 [1,5,0,2,0,8,10,0,9,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step107503 : Forces 13 101 11 [1,5,0,2,0,8,10,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step173732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173733⟩, True.intro⟩, step173734⟩, True.intro⟩, True.intro⟩, step173735⟩, True.intro⟩, step173736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173737 : Forces 13 101 12 [1,5,0,2,0,8,0,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173738 : Forces 13 101 12 [1,5,11,2,0,8,0,10,9,0,3,4] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step173739 : Forces 13 101 12 [1,5,0,2,11,8,0,10,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step173740 : Forces 13 101 12 [1,5,0,2,0,8,11,10,9,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step173741 : Forces 13 101 12 [1,5,0,2,0,8,0,10,9,11,3,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107504 : Forces 13 101 11 [1,5,0,2,0,8,0,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step173737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173738⟩, True.intro⟩, step173739⟩, True.intro⟩, step173740⟩, True.intro⟩, True.intro⟩, step173741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107505 : Forces 13 101 11 [1,5,0,2,0,8,0,0,9,10,3,4] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step55708 : Forces 13 101 10 [1,5,0,2,0,8,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step107500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107501⟩, True.intro⟩, step107502⟩, True.intro⟩, step107503⟩, step107504⟩, True.intro⟩, step107505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107506 : Forces 13 101 11 [1,5,0,2,0,8,0,0,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107507 : Forces 13 101 11 [1,5,10,2,0,8,0,0,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step107508 : Forces 13 101 11 [1,5,0,2,10,8,0,0,0,9,3,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step173742 : Forces 13 101 12 [1,5,0,2,0,8,10,0,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step173743 : Forces 13 101 12 [1,5,11,2,0,8,10,0,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step173744 : Forces 13 101 12 [1,5,0,2,11,8,10,0,0,9,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x1954841c420c2c518828c2),(3333,p 0x264210),(1112,p 0x4210)] ?_
  decide +kernel

theorem step353003 : Forces 13 101 14 [1,5,0,2,0,8,10,11,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353004 : Forces 13 101 14 [1,5,13,2,0,8,10,11,0,9,3,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step353005 : Forces 13 101 14 [1,5,0,2,13,8,10,11,0,9,3,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step353006 : Forces 13 101 14 [1,5,0,2,0,8,10,11,13,9,3,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step262014 : Forces 13 101 13 [1,5,0,2,0,8,10,11,0,9,3,4] [] Required := by
  refine splitGap ?_ step353003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353004⟩, True.intro⟩, step353005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173745 : Forces 13 101 12 [1,5,0,2,0,8,10,11,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step262014
  decide +kernel

theorem step173746 : Forces 13 101 12 [1,5,0,2,0,8,10,0,11,9,3,4] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step107509 : Forces 13 101 11 [1,5,0,2,0,8,10,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step173742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173743⟩, True.intro⟩, step173744⟩, True.intro⟩, True.intro⟩, step173745⟩, step173746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173747 : Forces 13 101 12 [1,5,0,2,0,8,0,10,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173748 : Forces 13 101 12 [1,5,11,2,0,8,0,10,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step173749 : Forces 13 101 12 [1,5,0,2,11,8,0,10,0,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x64b4a0990730739439c834518828c2),(2,p 0x94a439ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step353007 : Forces 13 101 14 [1,5,0,2,0,8,11,10,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353008 : Forces 13 101 14 [1,5,13,2,0,8,11,10,0,9,3,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step353009 : Forces 13 101 14 [1,5,0,2,13,8,11,10,0,9,3,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step353010 : Forces 13 101 14 [1,5,0,2,0,8,11,10,13,9,3,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step262015 : Forces 13 101 13 [1,5,0,2,0,8,11,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step353007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353008⟩, True.intro⟩, step353009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173750 : Forces 13 101 12 [1,5,0,2,0,8,11,10,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step262015
  decide +kernel

theorem step173751 : Forces 13 101 12 [1,5,0,2,0,8,0,10,11,9,3,4] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107510 : Forces 13 101 11 [1,5,0,2,0,8,0,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step173747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173748⟩, True.intro⟩, step173749⟩, True.intro⟩, step173750⟩, True.intro⟩, step173751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107511 : Forces 13 101 11 [1,5,0,2,0,8,0,0,10,9,3,4] [] Required := by
  refine priced 7 [(1,p 0x5d320e61e39482c418820c2)] ?_
  decide +kernel

theorem step55709 : Forces 13 101 10 [1,5,0,2,0,8,0,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step107506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107507⟩, True.intro⟩, step107508⟩, True.intro⟩, step107509⟩, step107510⟩, step107511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25167 : Forces 13 101 9 [1,5,0,2,0,8,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step55703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55704⟩, True.intro⟩, step55705⟩, True.intro⟩, step55706⟩, step55707⟩, step55708⟩, step55709⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
