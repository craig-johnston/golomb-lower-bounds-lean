import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77852 : Forces 13 101 10 [1,4,0,7,0,3,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77853 : Forces 13 101 10 [1,4,9,7,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step138091 : Forces 13 101 11 [1,4,0,7,9,3,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step138092 : Forces 13 101 11 [1,4,10,7,9,3,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step214953 : Forces 13 101 12 [1,4,0,7,9,3,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step214954 : Forces 13 101 12 [1,4,11,7,9,3,10,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step214955 : Forces 13 101 12 [1,4,0,7,9,3,10,11,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x32c94940949c4a4c34618830c2),(3334,p 0x2a4a52),(833,p 0x5294)] ?_
  decide +kernel

theorem step419938 : Forces 13 101 15 [1,4,0,7,9,3,10,0,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419939 : Forces 13 101 15 [1,4,14,7,9,3,10,0,11,0,6,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step419940 : Forces 13 101 15 [1,4,0,7,9,3,10,14,11,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x64c524529034618830c2)] ?_
  decide +kernel

theorem step419941 : Forces 13 101 15 [1,4,0,7,9,3,10,0,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380000 : Forces 13 101 14 [1,4,0,7,9,3,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step419938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419940⟩, True.intro⟩, step419941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307614 : Forces 13 101 13 [1,4,0,7,9,3,10,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step380000
  decide +kernel

theorem step214956 : Forces 13 101 12 [1,4,0,7,9,3,10,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307614
  decide +kernel

theorem step214957 : Forces 13 101 12 [1,4,0,7,9,3,10,0,0,11,6,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step138093 : Forces 13 101 11 [1,4,0,7,9,3,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step214953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214955⟩, step214956⟩, step214957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214958 : Forces 13 101 12 [1,4,0,7,9,3,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step214959 : Forces 13 101 12 [1,4,11,7,9,3,0,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step380001 : Forces 13 101 14 [1,4,0,7,9,3,11,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380002 : Forces 13 101 14 [1,4,13,7,9,3,11,10,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step380003 : Forces 13 101 14 [1,4,0,7,9,3,11,10,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380004 : Forces 13 101 14 [1,4,0,7,9,3,11,10,0,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step307615 : Forces 13 101 13 [1,4,0,7,9,3,11,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step380001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380003⟩, step380004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214960 : Forces 13 101 12 [1,4,0,7,9,3,11,10,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307615
  decide +kernel

theorem step380005 : Forces 13 101 14 [1,4,0,7,9,3,0,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380006 : Forces 13 101 14 [1,4,13,7,9,3,0,10,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380007 : Forces 13 101 14 [1,4,0,7,9,3,13,10,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step380008 : Forces 13 101 14 [1,4,0,7,9,3,0,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307616 : Forces 13 101 13 [1,4,0,7,9,3,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step380005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380007⟩, True.intro⟩, True.intro⟩, step380008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214961 : Forces 13 101 12 [1,4,0,7,9,3,0,10,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307616
  decide +kernel

theorem step214962 : Forces 13 101 12 [1,4,0,7,9,3,0,10,0,11,6,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step138094 : Forces 13 101 11 [1,4,0,7,9,3,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step214958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214960⟩, True.intro⟩, step214961⟩, step214962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214963 : Forces 13 101 12 [1,4,0,7,9,3,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step214964 : Forces 13 101 12 [1,4,11,7,9,3,0,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step380009 : Forces 13 101 14 [1,4,0,7,9,3,11,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380010 : Forces 13 101 14 [1,4,13,7,9,3,11,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step380011 : Forces 13 101 14 [1,4,0,7,9,3,11,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380012 : Forces 13 101 14 [1,4,0,7,9,3,11,0,10,13,6,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step307617 : Forces 13 101 13 [1,4,0,7,9,3,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step380009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380011⟩, True.intro⟩, step380012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214965 : Forces 13 101 12 [1,4,0,7,9,3,11,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307617
  decide +kernel

theorem step380013 : Forces 13 101 14 [1,4,0,7,9,3,0,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380014 : Forces 13 101 14 [1,4,13,7,9,3,0,11,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380015 : Forces 13 101 14 [1,4,0,7,9,3,13,11,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step380016 : Forces 13 101 14 [1,4,0,7,9,3,0,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307618 : Forces 13 101 13 [1,4,0,7,9,3,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step380013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380015⟩, True.intro⟩, True.intro⟩, step380016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214966 : Forces 13 101 12 [1,4,0,7,9,3,0,11,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step307618
  decide +kernel

theorem step214967 : Forces 13 101 12 [1,4,0,7,9,3,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step138095 : Forces 13 101 11 [1,4,0,7,9,3,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step214963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214965⟩, step214966⟩, True.intro⟩, step214967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138096 : Forces 13 101 11 [1,4,0,7,9,3,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step77854 : Forces 13 101 10 [1,4,0,7,9,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step138091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138093⟩, step138094⟩, step138095⟩, step138096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138097 : Forces 13 101 11 [1,4,0,7,0,3,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step138098 : Forces 13 101 11 [1,4,10,7,0,3,9,0,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x32aa6420e21061e3148),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step214968 : Forces 13 101 12 [1,4,0,7,10,3,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step214969 : Forces 13 101 12 [1,4,11,7,10,3,9,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step214970 : Forces 13 101 12 [1,4,0,7,10,3,9,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step419942 : Forces 13 101 15 [1,4,0,7,10,3,9,0,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419943 : Forces 13 101 15 [1,4,14,7,10,3,9,0,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439240 : Forces 13 101 16 [1,4,0,7,10,3,9,14,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439241 : Forces 13 101 16 [1,4,15,7,10,3,9,14,11,0,6,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step439242 : Forces 13 101 16 [1,4,0,7,10,3,9,14,11,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step419944 : Forces 13 101 15 [1,4,0,7,10,3,9,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step439240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419945 : Forces 13 101 15 [1,4,0,7,10,3,9,0,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380017 : Forces 13 101 14 [1,4,0,7,10,3,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step419942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419944⟩, True.intro⟩, step419945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307619 : Forces 13 101 13 [1,4,0,7,10,3,9,0,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380017
  decide +kernel

theorem step214971 : Forces 13 101 12 [1,4,0,7,10,3,9,0,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307619
  decide +kernel

theorem step214972 : Forces 13 101 12 [1,4,0,7,10,3,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step138099 : Forces 13 101 11 [1,4,0,7,10,3,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step214968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214970⟩, step214971⟩, step214972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214973 : Forces 13 101 12 [1,4,0,7,0,3,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step214974 : Forces 13 101 12 [1,4,11,7,0,3,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step380018 : Forces 13 101 14 [1,4,0,7,11,3,9,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380019 : Forces 13 101 14 [1,4,13,7,11,3,9,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step380020 : Forces 13 101 14 [1,4,0,7,11,3,9,10,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380021 : Forces 13 101 14 [1,4,0,7,11,3,9,10,0,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step307620 : Forces 13 101 13 [1,4,0,7,11,3,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step380018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380020⟩, step380021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214975 : Forces 13 101 12 [1,4,0,7,11,3,9,10,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307620
  decide +kernel

theorem step380022 : Forces 13 101 14 [1,4,0,7,0,3,9,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step419946 : Forces 13 101 15 [1,4,13,7,0,3,9,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step419947 : Forces 13 101 15 [1,4,13,7,14,3,9,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step419948 : Forces 13 101 15 [1,4,13,7,0,3,9,10,11,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step380023 : Forces 13 101 14 [1,4,13,7,0,3,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step419946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419949 : Forces 13 101 15 [1,4,0,7,13,3,9,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419950 : Forces 13 101 15 [1,4,14,7,13,3,9,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step419951 : Forces 13 101 15 [1,4,0,7,13,3,9,10,11,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step380024 : Forces 13 101 14 [1,4,0,7,13,3,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step419949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380025 : Forces 13 101 14 [1,4,0,7,0,3,9,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307621 : Forces 13 101 13 [1,4,0,7,0,3,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step380022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380023⟩, True.intro⟩, step380024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214976 : Forces 13 101 12 [1,4,0,7,0,3,9,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307621
  decide +kernel

theorem step214977 : Forces 13 101 12 [1,4,0,7,0,3,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step138100 : Forces 13 101 11 [1,4,0,7,0,3,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step214973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214974⟩, True.intro⟩, step214975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214976⟩, step214977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214978 : Forces 13 101 12 [1,4,0,7,0,3,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step380026 : Forces 13 101 14 [1,4,11,7,0,3,9,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380027 : Forces 13 101 14 [1,4,11,7,13,3,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380028 : Forces 13 101 14 [1,4,11,7,0,3,9,13,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step380029 : Forces 13 101 14 [1,4,11,7,0,3,9,0,10,13,6,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step307622 : Forces 13 101 13 [1,4,11,7,0,3,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step380026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380027⟩, True.intro⟩, True.intro⟩, step380028⟩, True.intro⟩, step380029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214979 : Forces 13 101 12 [1,4,11,7,0,3,9,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307622
  decide +kernel

theorem step380030 : Forces 13 101 14 [1,4,0,7,11,3,9,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380031 : Forces 13 101 14 [1,4,13,7,11,3,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step380032 : Forces 13 101 14 [1,4,0,7,11,3,9,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380033 : Forces 13 101 14 [1,4,0,7,11,3,9,0,10,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step307623 : Forces 13 101 13 [1,4,0,7,11,3,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step380030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380032⟩, True.intro⟩, step380033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214980 : Forces 13 101 12 [1,4,0,7,11,3,9,0,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307623
  decide +kernel

theorem step380034 : Forces 13 101 14 [1,4,0,7,0,3,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380035 : Forces 13 101 14 [1,4,13,7,0,3,9,11,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step380036 : Forces 13 101 14 [1,4,0,7,13,3,9,11,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step380037 : Forces 13 101 14 [1,4,0,7,0,3,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307624 : Forces 13 101 13 [1,4,0,7,0,3,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step380034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380035⟩, True.intro⟩, step380036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214981 : Forces 13 101 12 [1,4,0,7,0,3,9,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step307624
  decide +kernel

theorem step380038 : Forces 13 101 14 [1,4,0,7,0,3,9,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380039 : Forces 13 101 14 [1,4,13,7,0,3,9,0,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step419952 : Forces 13 101 15 [1,4,0,7,13,3,9,0,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419953 : Forces 13 101 15 [1,4,14,7,13,3,9,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419954 : Forces 13 101 15 [1,4,0,7,13,3,9,14,10,11,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step380040 : Forces 13 101 14 [1,4,0,7,13,3,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step419952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419955 : Forces 13 101 15 [1,4,0,7,0,3,9,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419956 : Forces 13 101 15 [1,4,14,7,0,3,9,13,10,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419957 : Forces 13 101 15 [1,4,0,7,14,3,9,13,10,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step380041 : Forces 13 101 14 [1,4,0,7,0,3,9,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step419955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419956⟩, True.intro⟩, step419957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307625 : Forces 13 101 13 [1,4,0,7,0,3,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step380038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380039⟩, True.intro⟩, step380040⟩, True.intro⟩, True.intro⟩, step380041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214982 : Forces 13 101 12 [1,4,0,7,0,3,9,0,10,11,6,2] [] Required := by
  refine advance 5 7 ?_ step307625
  decide +kernel

theorem step138101 : Forces 13 101 11 [1,4,0,7,0,3,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step214978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214979⟩, True.intro⟩, step214980⟩, True.intro⟩, True.intro⟩, step214981⟩, True.intro⟩, step214982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214983 : Forces 13 101 12 [1,4,0,7,0,3,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step214984 : Forces 13 101 12 [1,4,11,7,0,3,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step214985 : Forces 13 101 12 [1,4,0,7,11,3,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step380042 : Forces 13 101 14 [1,4,0,7,0,3,9,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380043 : Forces 13 101 14 [1,4,13,7,0,3,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380044 : Forces 13 101 14 [1,4,0,7,13,3,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step380045 : Forces 13 101 14 [1,4,0,7,0,3,9,11,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step307626 : Forces 13 101 13 [1,4,0,7,0,3,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step380042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380043⟩, True.intro⟩, step380044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214986 : Forces 13 101 12 [1,4,0,7,0,3,9,11,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step307626
  decide +kernel

theorem step380046 : Forces 13 101 14 [1,4,0,7,0,3,9,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380047 : Forces 13 101 14 [1,4,13,7,0,3,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380048 : Forces 13 101 14 [1,4,0,7,13,3,9,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step419958 : Forces 13 101 15 [1,4,0,7,0,3,9,13,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419959 : Forces 13 101 15 [1,4,14,7,0,3,9,13,11,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step419960 : Forces 13 101 15 [1,4,0,7,14,3,9,13,11,10,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step380049 : Forces 13 101 14 [1,4,0,7,0,3,9,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step419958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419959⟩, True.intro⟩, step419960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307627 : Forces 13 101 13 [1,4,0,7,0,3,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step380046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380047⟩, True.intro⟩, step380048⟩, True.intro⟩, True.intro⟩, step380049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214987 : Forces 13 101 12 [1,4,0,7,0,3,9,0,11,10,6,2] [] Required := by
  refine advance 5 7 ?_ step307627
  decide +kernel

theorem step138102 : Forces 13 101 11 [1,4,0,7,0,3,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step214983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214984⟩, True.intro⟩, step214985⟩, True.intro⟩, True.intro⟩, step214986⟩, step214987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77855 : Forces 13 101 10 [1,4,0,7,0,3,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step138097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138098⟩, True.intro⟩, step138099⟩, True.intro⟩, True.intro⟩, step138100⟩, step138101⟩, step138102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138103 : Forces 13 101 11 [1,4,0,7,0,3,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138104 : Forces 13 101 11 [1,4,10,7,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step214988 : Forces 13 101 12 [1,4,0,7,10,3,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step214989 : Forces 13 101 12 [1,4,11,7,10,3,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step214990 : Forces 13 101 12 [1,4,0,7,10,3,11,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step214991 : Forces 13 101 12 [1,4,0,7,10,3,0,9,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step214992 : Forces 13 101 12 [1,4,0,7,10,3,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step138105 : Forces 13 101 11 [1,4,0,7,10,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step214988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214990⟩, True.intro⟩, step214991⟩, step214992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214993 : Forces 13 101 12 [1,4,0,7,0,3,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step214994 : Forces 13 101 12 [1,4,11,7,0,3,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step307628 : Forces 13 101 13 [1,4,0,7,11,3,10,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step307629 : Forces 13 101 13 [1,4,12,7,11,3,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step307630 : Forces 13 101 13 [1,4,0,7,11,3,10,9,12,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step307631 : Forces 13 101 13 [1,4,0,7,11,3,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step214995 : Forces 13 101 12 [1,4,0,7,11,3,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step307628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307630⟩, step307631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307632 : Forces 13 101 13 [1,4,0,7,0,3,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307633 : Forces 13 101 13 [1,4,12,7,0,3,10,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step307634 : Forces 13 101 13 [1,4,0,7,12,3,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step307635 : Forces 13 101 13 [1,4,0,7,0,3,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step214996 : Forces 13 101 12 [1,4,0,7,0,3,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step307632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307633⟩, True.intro⟩, step307634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214997 : Forces 13 101 12 [1,4,0,7,0,3,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step138106 : Forces 13 101 11 [1,4,0,7,0,3,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step214993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214994⟩, True.intro⟩, step214995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214996⟩, step214997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214998 : Forces 13 101 12 [1,4,0,7,0,3,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307636 : Forces 13 101 13 [1,4,11,7,0,3,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307637 : Forces 13 101 13 [1,4,11,7,12,3,0,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step307638 : Forces 13 101 13 [1,4,11,7,0,3,12,9,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step307639 : Forces 13 101 13 [1,4,11,7,0,3,0,9,10,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step214999 : Forces 13 101 12 [1,4,11,7,0,3,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step307636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307637⟩, True.intro⟩, step307638⟩, True.intro⟩, True.intro⟩, step307639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307640 : Forces 13 101 13 [1,4,0,7,11,3,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307641 : Forces 13 101 13 [1,4,12,7,11,3,0,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step307642 : Forces 13 101 13 [1,4,0,7,11,3,12,9,10,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step307643 : Forces 13 101 13 [1,4,0,7,11,3,0,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step215000 : Forces 13 101 12 [1,4,0,7,11,3,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step307640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307642⟩, True.intro⟩, True.intro⟩, step307643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307644 : Forces 13 101 13 [1,4,0,7,0,3,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307645 : Forces 13 101 13 [1,4,12,7,0,3,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step307646 : Forces 13 101 13 [1,4,0,7,12,3,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step307647 : Forces 13 101 13 [1,4,0,7,0,3,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step215001 : Forces 13 101 12 [1,4,0,7,0,3,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step307644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307645⟩, True.intro⟩, step307646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215002 : Forces 13 101 12 [1,4,0,7,0,3,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step138107 : Forces 13 101 11 [1,4,0,7,0,3,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step214998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214999⟩, True.intro⟩, step215000⟩, True.intro⟩, step215001⟩, True.intro⟩, True.intro⟩, step215002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215003 : Forces 13 101 12 [1,4,0,7,0,3,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215004 : Forces 13 101 12 [1,4,11,7,0,3,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step215005 : Forces 13 101 12 [1,4,0,7,11,3,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step307648 : Forces 13 101 13 [1,4,0,7,0,3,11,9,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307649 : Forces 13 101 13 [1,4,12,7,0,3,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step380050 : Forces 13 101 14 [1,4,0,7,12,3,11,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step380051 : Forces 13 101 14 [1,4,13,7,12,3,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380052 : Forces 13 101 14 [1,4,0,7,12,3,11,9,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step307650 : Forces 13 101 13 [1,4,0,7,12,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step380050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380053 : Forces 13 101 14 [1,4,0,7,0,3,11,9,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380054 : Forces 13 101 14 [1,4,13,7,0,3,11,9,12,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380055 : Forces 13 101 14 [1,4,0,7,13,3,11,9,12,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step307651 : Forces 13 101 13 [1,4,0,7,0,3,11,9,12,10,6,2] [] Required := by
  refine splitGap ?_ step380053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380054⟩, True.intro⟩, step380055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215006 : Forces 13 101 12 [1,4,0,7,0,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step307648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307649⟩, True.intro⟩, step307650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307652 : Forces 13 101 13 [1,4,0,7,0,3,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307653 : Forces 13 101 13 [1,4,12,7,0,3,0,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step380056 : Forces 13 101 14 [1,4,0,7,12,3,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step380057 : Forces 13 101 14 [1,4,13,7,12,3,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380058 : Forces 13 101 14 [1,4,0,7,12,3,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step307654 : Forces 13 101 13 [1,4,0,7,12,3,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step380056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307655 : Forces 13 101 13 [1,4,0,7,0,3,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step215007 : Forces 13 101 12 [1,4,0,7,0,3,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step307652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307653⟩, True.intro⟩, step307654⟩, True.intro⟩, step307655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138108 : Forces 13 101 11 [1,4,0,7,0,3,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step215003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215004⟩, True.intro⟩, step215005⟩, True.intro⟩, step215006⟩, True.intro⟩, step215007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77856 : Forces 13 101 10 [1,4,0,7,0,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step138103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138104⟩, True.intro⟩, step138105⟩, True.intro⟩, step138106⟩, True.intro⟩, step138107⟩, step138108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138109 : Forces 13 101 11 [1,4,0,7,0,3,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138110 : Forces 13 101 11 [1,4,10,7,0,3,0,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step215008 : Forces 13 101 12 [1,4,0,7,10,3,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step215009 : Forces 13 101 12 [1,4,11,7,10,3,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step307656 : Forces 13 101 13 [1,4,0,7,10,3,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step307657 : Forces 13 101 13 [1,4,12,7,10,3,11,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step439243 : Forces 13 101 16 [1,4,0,7,10,3,11,12,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439244 : Forces 13 101 16 [1,4,15,7,10,3,11,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step439245 : Forces 13 101 16 [1,4,0,7,10,3,11,12,9,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step419961 : Forces 13 101 15 [1,4,0,7,10,3,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step439243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380059 : Forces 13 101 14 [1,4,0,7,10,3,11,12,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step419961
  decide +kernel

theorem step307658 : Forces 13 101 13 [1,4,0,7,10,3,11,12,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380059
  decide +kernel

theorem step307659 : Forces 13 101 13 [1,4,0,7,10,3,11,0,9,12,6,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step215010 : Forces 13 101 12 [1,4,0,7,10,3,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307658⟩, True.intro⟩, step307659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215011 : Forces 13 101 12 [1,4,0,7,10,3,0,11,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step215012 : Forces 13 101 12 [1,4,0,7,10,3,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step138111 : Forces 13 101 11 [1,4,0,7,10,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step215008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215010⟩, step215011⟩, True.intro⟩, step215012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215013 : Forces 13 101 12 [1,4,0,7,0,3,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step307660 : Forces 13 101 13 [1,4,11,7,0,3,10,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step307661 : Forces 13 101 13 [1,4,11,7,12,3,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307662 : Forces 13 101 13 [1,4,11,7,0,3,10,12,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step307663 : Forces 13 101 13 [1,4,11,7,0,3,10,0,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step215014 : Forces 13 101 12 [1,4,11,7,0,3,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307661⟩, True.intro⟩, True.intro⟩, step307662⟩, True.intro⟩, step307663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307664 : Forces 13 101 13 [1,4,0,7,11,3,10,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step307665 : Forces 13 101 13 [1,4,12,7,11,3,10,0,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step307666 : Forces 13 101 13 [1,4,0,7,11,3,10,12,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step307667 : Forces 13 101 13 [1,4,0,7,11,3,10,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step215015 : Forces 13 101 12 [1,4,0,7,11,3,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307666⟩, True.intro⟩, step307667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307668 : Forces 13 101 13 [1,4,0,7,0,3,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307669 : Forces 13 101 13 [1,4,12,7,0,3,10,11,9,0,6,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step419962 : Forces 13 101 15 [1,4,0,7,12,3,10,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419963 : Forces 13 101 15 [1,4,14,7,12,3,10,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step419964 : Forces 13 101 15 [1,4,0,7,12,3,10,11,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step380060 : Forces 13 101 14 [1,4,0,7,12,3,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step419962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307670 : Forces 13 101 13 [1,4,0,7,12,3,10,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step380060
  decide +kernel

theorem step307671 : Forces 13 101 13 [1,4,0,7,0,3,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step215016 : Forces 13 101 12 [1,4,0,7,0,3,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step307668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307669⟩, True.intro⟩, step307670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307672 : Forces 13 101 13 [1,4,0,7,0,3,10,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307673 : Forces 13 101 13 [1,4,12,7,0,3,10,0,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step307674 : Forces 13 101 13 [1,4,0,7,12,3,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step419965 : Forces 13 101 15 [1,4,0,7,0,3,10,12,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419966 : Forces 13 101 15 [1,4,14,7,0,3,10,12,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419967 : Forces 13 101 15 [1,4,0,7,14,3,10,12,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step380061 : Forces 13 101 14 [1,4,0,7,0,3,10,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step419965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419966⟩, True.intro⟩, step419967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307675 : Forces 13 101 13 [1,4,0,7,0,3,10,12,9,11,6,2] [] Required := by
  refine advance 5 7 ?_ step380061
  decide +kernel

theorem step215017 : Forces 13 101 12 [1,4,0,7,0,3,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step307672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307673⟩, True.intro⟩, step307674⟩, True.intro⟩, True.intro⟩, step307675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138112 : Forces 13 101 11 [1,4,0,7,0,3,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step215013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215014⟩, True.intro⟩, step215015⟩, True.intro⟩, True.intro⟩, step215016⟩, True.intro⟩, step215017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215018 : Forces 13 101 12 [1,4,0,7,0,3,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307676 : Forces 13 101 13 [1,4,11,7,0,3,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307677 : Forces 13 101 13 [1,4,11,7,12,3,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step307678 : Forces 13 101 13 [1,4,11,7,0,3,12,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step307679 : Forces 13 101 13 [1,4,11,7,0,3,0,10,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step215019 : Forces 13 101 12 [1,4,11,7,0,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step307676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307677⟩, True.intro⟩, step307678⟩, True.intro⟩, True.intro⟩, step307679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307680 : Forces 13 101 13 [1,4,0,7,11,3,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307681 : Forces 13 101 13 [1,4,12,7,11,3,0,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step380062 : Forces 13 101 14 [1,4,0,7,11,3,12,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step380063 : Forces 13 101 14 [1,4,13,7,11,3,12,10,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step380064 : Forces 13 101 14 [1,4,0,7,11,3,12,10,9,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step307682 : Forces 13 101 13 [1,4,0,7,11,3,12,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step380062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307683 : Forces 13 101 13 [1,4,0,7,11,3,0,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step215020 : Forces 13 101 12 [1,4,0,7,11,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step307680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307682⟩, True.intro⟩, True.intro⟩, step307683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307684 : Forces 13 101 13 [1,4,0,7,0,3,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307685 : Forces 13 101 13 [1,4,12,7,0,3,11,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step307686 : Forces 13 101 13 [1,4,0,7,12,3,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step307687 : Forces 13 101 13 [1,4,0,7,0,3,11,10,9,12,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step215021 : Forces 13 101 12 [1,4,0,7,0,3,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step307684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307685⟩, True.intro⟩, step307686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215022 : Forces 13 101 12 [1,4,0,7,0,3,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step138113 : Forces 13 101 11 [1,4,0,7,0,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step215018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215019⟩, True.intro⟩, step215020⟩, True.intro⟩, step215021⟩, True.intro⟩, True.intro⟩, step215022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215023 : Forces 13 101 12 [1,4,0,7,0,3,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215024 : Forces 13 101 12 [1,4,11,7,0,3,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step215025 : Forces 13 101 12 [1,4,0,7,11,3,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step307688 : Forces 13 101 13 [1,4,0,7,0,3,11,0,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307689 : Forces 13 101 13 [1,4,12,7,0,3,11,0,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step307690 : Forces 13 101 13 [1,4,0,7,12,3,11,0,9,10,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step380065 : Forces 13 101 14 [1,4,0,7,0,3,11,12,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380066 : Forces 13 101 14 [1,4,13,7,0,3,11,12,9,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380067 : Forces 13 101 14 [1,4,0,7,13,3,11,12,9,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step307691 : Forces 13 101 13 [1,4,0,7,0,3,11,12,9,10,6,2] [] Required := by
  refine splitGap ?_ step380065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380066⟩, True.intro⟩, step380067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215026 : Forces 13 101 12 [1,4,0,7,0,3,11,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step307688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307689⟩, True.intro⟩, step307690⟩, True.intro⟩, True.intro⟩, step307691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307692 : Forces 13 101 13 [1,4,0,7,0,3,0,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307693 : Forces 13 101 13 [1,4,12,7,0,3,0,11,9,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step307694 : Forces 13 101 13 [1,4,0,7,12,3,0,11,9,10,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step380068 : Forces 13 101 14 [1,4,0,7,0,3,12,11,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380069 : Forces 13 101 14 [1,4,13,7,0,3,12,11,9,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380070 : Forces 13 101 14 [1,4,0,7,13,3,12,11,9,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step307695 : Forces 13 101 13 [1,4,0,7,0,3,12,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step380068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380069⟩, True.intro⟩, step380070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215027 : Forces 13 101 12 [1,4,0,7,0,3,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step307692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307693⟩, True.intro⟩, step307694⟩, True.intro⟩, step307695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138114 : Forces 13 101 11 [1,4,0,7,0,3,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step215023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215024⟩, True.intro⟩, step215025⟩, True.intro⟩, step215026⟩, step215027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77857 : Forces 13 101 10 [1,4,0,7,0,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step138109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138110⟩, True.intro⟩, step138111⟩, True.intro⟩, step138112⟩, step138113⟩, True.intro⟩, step138114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138115 : Forces 13 101 11 [1,4,0,7,0,3,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138116 : Forces 13 101 11 [1,4,10,7,0,3,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step138117 : Forces 13 101 11 [1,4,0,7,10,3,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step215028 : Forces 13 101 12 [1,4,0,7,0,3,10,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215029 : Forces 13 101 12 [1,4,11,7,0,3,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307696 : Forces 13 101 13 [1,4,0,7,11,3,10,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step307697 : Forces 13 101 13 [1,4,12,7,11,3,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step447068 : Forces 13 101 17 [1,4,0,7,11,3,10,12,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447069 : Forces 13 101 17 [1,4,16,7,11,3,10,12,0,9,6,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step447070 : Forces 13 101 17 [1,4,0,7,11,3,10,12,16,9,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step439246 : Forces 13 101 16 [1,4,0,7,11,3,10,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step447068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419968 : Forces 13 101 15 [1,4,0,7,11,3,10,12,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step439246
  decide +kernel

theorem step380071 : Forces 13 101 14 [1,4,0,7,11,3,10,12,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step419968
  decide +kernel

theorem step307698 : Forces 13 101 13 [1,4,0,7,11,3,10,12,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step380071
  decide +kernel

theorem step307699 : Forces 13 101 13 [1,4,0,7,11,3,10,0,12,9,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step215030 : Forces 13 101 12 [1,4,0,7,11,3,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step307696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307698⟩, step307699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307700 : Forces 13 101 13 [1,4,0,7,0,3,10,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307701 : Forces 13 101 13 [1,4,12,7,0,3,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307702 : Forces 13 101 13 [1,4,0,7,12,3,10,11,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307703 : Forces 13 101 13 [1,4,0,7,0,3,10,11,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step215031 : Forces 13 101 12 [1,4,0,7,0,3,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step307700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307701⟩, True.intro⟩, step307702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307704 : Forces 13 101 13 [1,4,0,7,0,3,10,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307705 : Forces 13 101 13 [1,4,12,7,0,3,10,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307706 : Forces 13 101 13 [1,4,0,7,12,3,10,0,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step419969 : Forces 13 101 15 [1,4,0,7,0,3,10,12,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step419970 : Forces 13 101 15 [1,4,14,7,0,3,10,12,11,9,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step419971 : Forces 13 101 15 [1,4,0,7,14,3,10,12,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step380072 : Forces 13 101 14 [1,4,0,7,0,3,10,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step419969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419970⟩, True.intro⟩, step419971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307707 : Forces 13 101 13 [1,4,0,7,0,3,10,12,11,9,6,2] [] Required := by
  refine advance 5 7 ?_ step380072
  decide +kernel

theorem step215032 : Forces 13 101 12 [1,4,0,7,0,3,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step307704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307705⟩, True.intro⟩, step307706⟩, True.intro⟩, True.intro⟩, step307707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138118 : Forces 13 101 11 [1,4,0,7,0,3,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step215028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215029⟩, True.intro⟩, step215030⟩, True.intro⟩, True.intro⟩, step215031⟩, step215032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215033 : Forces 13 101 12 [1,4,0,7,0,3,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215034 : Forces 13 101 12 [1,4,11,7,0,3,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307708 : Forces 13 101 13 [1,4,0,7,11,3,0,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307709 : Forces 13 101 13 [1,4,12,7,11,3,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307710 : Forces 13 101 13 [1,4,0,7,11,3,12,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step307711 : Forces 13 101 13 [1,4,0,7,11,3,0,10,12,9,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step215035 : Forces 13 101 12 [1,4,0,7,11,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step307708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307710⟩, True.intro⟩, step307711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307712 : Forces 13 101 13 [1,4,0,7,0,3,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307713 : Forces 13 101 13 [1,4,12,7,0,3,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307714 : Forces 13 101 13 [1,4,0,7,12,3,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307715 : Forces 13 101 13 [1,4,0,7,0,3,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step215036 : Forces 13 101 12 [1,4,0,7,0,3,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step307712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307713⟩, True.intro⟩, step307714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307716 : Forces 13 101 13 [1,4,0,7,0,3,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307717 : Forces 13 101 13 [1,4,12,7,0,3,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307718 : Forces 13 101 13 [1,4,0,7,12,3,0,10,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307719 : Forces 13 101 13 [1,4,0,7,0,3,12,10,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215037 : Forces 13 101 12 [1,4,0,7,0,3,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step307716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307717⟩, True.intro⟩, step307718⟩, True.intro⟩, step307719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138119 : Forces 13 101 11 [1,4,0,7,0,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step215033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215034⟩, True.intro⟩, step215035⟩, True.intro⟩, step215036⟩, True.intro⟩, step215037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215038 : Forces 13 101 12 [1,4,0,7,0,3,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215039 : Forces 13 101 12 [1,4,11,7,0,3,0,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307720 : Forces 13 101 13 [1,4,0,7,11,3,0,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step307721 : Forces 13 101 13 [1,4,12,7,11,3,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307722 : Forces 13 101 13 [1,4,0,7,11,3,12,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step380073 : Forces 13 101 14 [1,4,0,7,11,3,0,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step380074 : Forces 13 101 14 [1,4,13,7,11,3,0,12,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380075 : Forces 13 101 14 [1,4,0,7,11,3,13,12,10,9,6,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step307723 : Forces 13 101 13 [1,4,0,7,11,3,0,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step380073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215040 : Forces 13 101 12 [1,4,0,7,11,3,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step307720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307722⟩, step307723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307724 : Forces 13 101 13 [1,4,0,7,0,3,11,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307725 : Forces 13 101 13 [1,4,12,7,0,3,11,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307726 : Forces 13 101 13 [1,4,0,7,12,3,11,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step380076 : Forces 13 101 14 [1,4,0,7,0,3,11,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380077 : Forces 13 101 14 [1,4,13,7,0,3,11,12,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380078 : Forces 13 101 14 [1,4,0,7,13,3,11,12,10,9,6,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step307727 : Forces 13 101 13 [1,4,0,7,0,3,11,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step380076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380077⟩, True.intro⟩, step380078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215041 : Forces 13 101 12 [1,4,0,7,0,3,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step307724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307725⟩, True.intro⟩, step307726⟩, True.intro⟩, True.intro⟩, step307727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307728 : Forces 13 101 13 [1,4,0,7,0,3,0,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307729 : Forces 13 101 13 [1,4,12,7,0,3,0,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307730 : Forces 13 101 13 [1,4,0,7,12,3,0,11,10,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307731 : Forces 13 101 13 [1,4,0,7,0,3,12,11,10,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215042 : Forces 13 101 12 [1,4,0,7,0,3,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step307728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307729⟩, True.intro⟩, step307730⟩, True.intro⟩, step307731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138120 : Forces 13 101 11 [1,4,0,7,0,3,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step215038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215039⟩, True.intro⟩, step215040⟩, True.intro⟩, step215041⟩, step215042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77858 : Forces 13 101 10 [1,4,0,7,0,3,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step138115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138116⟩, True.intro⟩, step138117⟩, True.intro⟩, step138118⟩, step138119⟩, step138120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36866 : Forces 13 101 9 [1,4,0,7,0,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step77852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77853⟩, True.intro⟩, step77854⟩, True.intro⟩, step77855⟩, step77856⟩, step77857⟩, step77858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16470 : Forces 13 101 8 [1,4,0,7,0,3,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36866
  decide +kernel

end Pure13L101
