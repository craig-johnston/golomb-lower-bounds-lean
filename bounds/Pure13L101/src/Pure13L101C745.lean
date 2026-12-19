import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121800 : Forces 13 101 11 [1,7,0,6,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step194373 : Forces 13 101 12 [1,7,10,6,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194374 : Forces 13 101 12 [1,7,10,6,11,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step194375 : Forces 13 101 12 [1,7,10,6,0,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step283077 : Forces 13 101 13 [1,7,10,6,0,9,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283078 : Forces 13 101 13 [1,7,10,6,12,9,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283079 : Forces 13 101 13 [1,7,10,6,0,9,12,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step283080 : Forces 13 101 13 [1,7,10,6,0,9,0,4,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194376 : Forces 13 101 12 [1,7,10,6,0,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283078⟩, True.intro⟩, step283079⟩, True.intro⟩, True.intro⟩, step283080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194377 : Forces 13 101 12 [1,7,10,6,0,9,0,4,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121801 : Forces 13 101 11 [1,7,10,6,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194374⟩, True.intro⟩, step194375⟩, True.intro⟩, step194376⟩, step194377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194378 : Forces 13 101 12 [1,7,0,6,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194379 : Forces 13 101 12 [1,7,11,6,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step283081 : Forces 13 101 13 [1,7,0,6,10,9,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283082 : Forces 13 101 13 [1,7,12,6,10,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step283083 : Forces 13 101 13 [1,7,0,6,10,9,11,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step365698 : Forces 13 101 14 [1,7,0,6,10,9,11,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step365699 : Forces 13 101 14 [1,7,13,6,10,9,11,4,0,12,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step365700 : Forces 13 101 14 [1,7,0,6,10,9,11,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283084 : Forces 13 101 13 [1,7,0,6,10,9,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194380 : Forces 13 101 12 [1,7,0,6,10,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283083⟩, step283084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283085 : Forces 13 101 13 [1,7,0,6,10,9,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283086 : Forces 13 101 13 [1,7,12,6,10,9,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step283087 : Forces 13 101 13 [1,7,0,6,10,9,12,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step283088 : Forces 13 101 13 [1,7,0,6,10,9,0,4,11,12,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step194381 : Forces 13 101 12 [1,7,0,6,10,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283087⟩, True.intro⟩, True.intro⟩, step283088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194382 : Forces 13 101 12 [1,7,0,6,10,9,0,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121802 : Forces 13 101 11 [1,7,0,6,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194380⟩, True.intro⟩, step194381⟩, step194382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194383 : Forces 13 101 12 [1,7,0,6,0,9,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194384 : Forces 13 101 12 [1,7,11,6,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283089 : Forces 13 101 13 [1,7,0,6,11,9,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283090 : Forces 13 101 13 [1,7,12,6,11,9,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step283091 : Forces 13 101 13 [1,7,0,6,11,9,10,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283092 : Forces 13 101 13 [1,7,0,6,11,9,10,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194385 : Forces 13 101 12 [1,7,0,6,11,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283091⟩, step283092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283093 : Forces 13 101 13 [1,7,0,6,0,9,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283094 : Forces 13 101 13 [1,7,12,6,0,9,10,4,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step365701 : Forces 13 101 14 [1,7,0,6,12,9,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365702 : Forces 13 101 14 [1,7,13,6,12,9,10,4,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step365703 : Forces 13 101 14 [1,7,0,6,12,9,10,4,11,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283095 : Forces 13 101 13 [1,7,0,6,12,9,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283096 : Forces 13 101 13 [1,7,0,6,0,9,10,4,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194386 : Forces 13 101 12 [1,7,0,6,0,9,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283094⟩, True.intro⟩, step283095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283097 : Forces 13 101 13 [1,7,0,6,0,9,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step283098 : Forces 13 101 13 [1,7,12,6,0,9,10,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step435961 : Forces 13 101 16 [1,7,0,6,12,9,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435962 : Forces 13 101 16 [1,7,15,6,12,9,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step435963 : Forces 13 101 16 [1,7,0,6,12,9,10,4,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step412529 : Forces 13 101 15 [1,7,0,6,12,9,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365704 : Forces 13 101 14 [1,7,0,6,12,9,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412529
  decide +kernel

theorem step283099 : Forces 13 101 13 [1,7,0,6,12,9,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365704
  decide +kernel

theorem step283100 : Forces 13 101 13 [1,7,0,6,0,9,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194387 : Forces 13 101 12 [1,7,0,6,0,9,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283098⟩, True.intro⟩, step283099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121803 : Forces 13 101 11 [1,7,0,6,0,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194384⟩, True.intro⟩, step194385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194386⟩, step194387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194388 : Forces 13 101 12 [1,7,0,6,0,9,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283101 : Forces 13 101 13 [1,7,11,6,0,9,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283102 : Forces 13 101 13 [1,7,11,6,12,9,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283103 : Forces 13 101 13 [1,7,11,6,0,9,12,4,10,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step283104 : Forces 13 101 13 [1,7,11,6,0,9,0,4,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194389 : Forces 13 101 12 [1,7,11,6,0,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283102⟩, True.intro⟩, step283103⟩, True.intro⟩, True.intro⟩, step283104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283105 : Forces 13 101 13 [1,7,0,6,11,9,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283106 : Forces 13 101 13 [1,7,12,6,11,9,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step283107 : Forces 13 101 13 [1,7,0,6,11,9,12,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283108 : Forces 13 101 13 [1,7,0,6,11,9,0,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194390 : Forces 13 101 12 [1,7,0,6,11,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283107⟩, True.intro⟩, True.intro⟩, step283108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283109 : Forces 13 101 13 [1,7,0,6,0,9,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283110 : Forces 13 101 13 [1,7,12,6,0,9,11,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step365705 : Forces 13 101 14 [1,7,0,6,12,9,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365706 : Forces 13 101 14 [1,7,13,6,12,9,11,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step365707 : Forces 13 101 14 [1,7,0,6,12,9,11,4,10,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283111 : Forces 13 101 13 [1,7,0,6,12,9,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283112 : Forces 13 101 13 [1,7,0,6,0,9,11,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194391 : Forces 13 101 12 [1,7,0,6,0,9,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283110⟩, True.intro⟩, step283111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194392 : Forces 13 101 12 [1,7,0,6,0,9,0,4,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step121804 : Forces 13 101 11 [1,7,0,6,0,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194389⟩, True.intro⟩, step194390⟩, True.intro⟩, step194391⟩, True.intro⟩, True.intro⟩, step194392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194393 : Forces 13 101 12 [1,7,0,6,0,9,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365708 : Forces 13 101 14 [1,7,11,6,0,9,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step365709 : Forces 13 101 14 [1,7,11,6,13,9,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step365710 : Forces 13 101 14 [1,7,11,6,0,9,13,4,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step365711 : Forces 13 101 14 [1,7,11,6,0,9,0,4,13,10,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step283113 : Forces 13 101 13 [1,7,11,6,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365709⟩, True.intro⟩, step365710⟩, True.intro⟩, step365711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194394 : Forces 13 101 12 [1,7,11,6,0,9,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283113
  decide +kernel

theorem step365712 : Forces 13 101 14 [1,7,0,6,11,9,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365713 : Forces 13 101 14 [1,7,13,6,11,9,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step365714 : Forces 13 101 14 [1,7,0,6,11,9,13,4,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step365715 : Forces 13 101 14 [1,7,0,6,11,9,0,4,13,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step283114 : Forces 13 101 13 [1,7,0,6,11,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365714⟩, True.intro⟩, step365715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194395 : Forces 13 101 12 [1,7,0,6,11,9,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283114
  decide +kernel

theorem step194396 : Forces 13 101 12 [1,7,0,6,0,9,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194397 : Forces 13 101 12 [1,7,0,6,0,9,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121805 : Forces 13 101 11 [1,7,0,6,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194394⟩, True.intro⟩, step194395⟩, True.intro⟩, step194396⟩, True.intro⟩, step194397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66484 : Forces 13 101 10 [1,7,0,6,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121801⟩, True.intro⟩, step121802⟩, True.intro⟩, step121803⟩, True.intro⟩, step121804⟩, step121805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121806 : Forces 13 101 11 [1,7,0,6,0,0,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step194398 : Forces 13 101 12 [1,7,10,6,0,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step194399 : Forces 13 101 12 [1,7,10,6,11,0,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step194400 : Forces 13 101 12 [1,7,10,6,0,11,9,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step194401 : Forces 13 101 12 [1,7,10,6,0,0,9,4,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step194402 : Forces 13 101 12 [1,7,10,6,0,0,9,4,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121807 : Forces 13 101 11 [1,7,10,6,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194399⟩, step194400⟩, True.intro⟩, True.intro⟩, step194401⟩, step194402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194403 : Forces 13 101 12 [1,7,0,6,10,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step283115 : Forces 13 101 13 [1,7,11,6,10,0,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step283116 : Forces 13 101 13 [1,7,11,6,10,12,9,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step283117 : Forces 13 101 13 [1,7,11,6,10,0,9,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step283118 : Forces 13 101 13 [1,7,11,6,10,0,9,4,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194404 : Forces 13 101 12 [1,7,11,6,10,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283116⟩, True.intro⟩, True.intro⟩, step283117⟩, step283118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283119 : Forces 13 101 13 [1,7,0,6,10,11,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283120 : Forces 13 101 13 [1,7,12,6,10,11,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step283121 : Forces 13 101 13 [1,7,0,6,10,11,9,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step435964 : Forces 13 101 16 [1,7,0,6,10,11,9,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435965 : Forces 13 101 16 [1,7,15,6,10,11,9,4,0,12,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step435966 : Forces 13 101 16 [1,7,0,6,10,11,9,4,15,12,2,3] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step412530 : Forces 13 101 15 [1,7,0,6,10,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step435964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365716 : Forces 13 101 14 [1,7,0,6,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412530
  decide +kernel

theorem step283122 : Forces 13 101 13 [1,7,0,6,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 6 8 ?_ step365716
  decide +kernel

theorem step194405 : Forces 13 101 12 [1,7,0,6,10,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283121⟩, step283122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283123 : Forces 13 101 13 [1,7,0,6,10,0,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step412531 : Forces 13 101 15 [1,7,12,6,10,0,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412532 : Forces 13 101 15 [1,7,12,6,10,14,9,4,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step412533 : Forces 13 101 15 [1,7,12,6,10,0,9,4,11,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365717 : Forces 13 101 14 [1,7,12,6,10,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283124 : Forces 13 101 13 [1,7,12,6,10,0,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365717
  decide +kernel

theorem step283125 : Forces 13 101 13 [1,7,0,6,10,12,9,4,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step283126 : Forces 13 101 13 [1,7,0,6,10,0,9,4,11,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step194406 : Forces 13 101 12 [1,7,0,6,10,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283124⟩, True.intro⟩, True.intro⟩, step283125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194407 : Forces 13 101 12 [1,7,0,6,10,0,9,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121808 : Forces 13 101 11 [1,7,0,6,10,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194404⟩, True.intro⟩, True.intro⟩, step194405⟩, True.intro⟩, True.intro⟩, step194406⟩, step194407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194408 : Forces 13 101 12 [1,7,0,6,0,10,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194409 : Forces 13 101 12 [1,7,11,6,0,10,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283127 : Forces 13 101 13 [1,7,0,6,11,10,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283128 : Forces 13 101 13 [1,7,12,6,11,10,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step412534 : Forces 13 101 15 [1,7,0,6,11,10,9,4,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412535 : Forces 13 101 15 [1,7,14,6,11,10,9,4,12,0,2,3] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step412536 : Forces 13 101 15 [1,7,0,6,11,10,9,4,12,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365718 : Forces 13 101 14 [1,7,0,6,11,10,9,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step412534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283129 : Forces 13 101 13 [1,7,0,6,11,10,9,4,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365718
  decide +kernel

theorem step283130 : Forces 13 101 13 [1,7,0,6,11,10,9,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194410 : Forces 13 101 12 [1,7,0,6,11,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283129⟩, step283130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283131 : Forces 13 101 13 [1,7,0,6,0,10,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283132 : Forces 13 101 13 [1,7,12,6,0,10,9,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step412537 : Forces 13 101 15 [1,7,0,6,12,10,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412538 : Forces 13 101 15 [1,7,14,6,12,10,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step412539 : Forces 13 101 15 [1,7,0,6,12,10,9,4,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365719 : Forces 13 101 14 [1,7,0,6,12,10,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283133 : Forces 13 101 13 [1,7,0,6,12,10,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365719
  decide +kernel

theorem step283134 : Forces 13 101 13 [1,7,0,6,0,10,9,4,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step194411 : Forces 13 101 12 [1,7,0,6,0,10,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283132⟩, True.intro⟩, step283133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194412 : Forces 13 101 12 [1,7,0,6,0,10,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121809 : Forces 13 101 11 [1,7,0,6,0,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194409⟩, True.intro⟩, step194410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194411⟩, step194412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194413 : Forces 13 101 12 [1,7,0,6,0,0,9,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step283135 : Forces 13 101 13 [1,7,11,6,0,0,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step283136 : Forces 13 101 13 [1,7,11,6,12,0,9,4,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283137 : Forces 13 101 13 [1,7,11,6,0,12,9,4,10,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step283138 : Forces 13 101 13 [1,7,11,6,0,0,9,4,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194414 : Forces 13 101 12 [1,7,11,6,0,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283136⟩, step283137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283139 : Forces 13 101 13 [1,7,0,6,11,0,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step435967 : Forces 13 101 16 [1,7,12,6,11,0,9,4,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step435968 : Forces 13 101 16 [1,7,12,6,11,15,9,4,10,0,2,3] [] Required := by
  refine collision 0 4 4 6 26 ?_
  decide +kernel

theorem step435969 : Forces 13 101 16 [1,7,12,6,11,0,9,4,10,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step412540 : Forces 13 101 15 [1,7,12,6,11,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step435967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365720 : Forces 13 101 14 [1,7,12,6,11,0,9,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412540
  decide +kernel

theorem step283140 : Forces 13 101 13 [1,7,12,6,11,0,9,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365720
  decide +kernel

theorem step283141 : Forces 13 101 13 [1,7,0,6,11,12,9,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step283142 : Forces 13 101 13 [1,7,0,6,11,0,9,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194415 : Forces 13 101 12 [1,7,0,6,11,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283140⟩, True.intro⟩, True.intro⟩, step283141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283143 : Forces 13 101 13 [1,7,0,6,0,11,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283144 : Forces 13 101 13 [1,7,12,6,0,11,9,4,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step283145 : Forces 13 101 13 [1,7,0,6,12,11,9,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step283146 : Forces 13 101 13 [1,7,0,6,0,11,9,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194416 : Forces 13 101 12 [1,7,0,6,0,11,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283144⟩, True.intro⟩, step283145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194417 : Forces 13 101 12 [1,7,0,6,0,0,9,4,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121810 : Forces 13 101 11 [1,7,0,6,0,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194414⟩, True.intro⟩, step194415⟩, step194416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194418 : Forces 13 101 12 [1,7,0,6,0,0,9,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step194419 : Forces 13 101 12 [1,7,11,6,0,0,9,4,0,10,2,3] [] Required := by
  refine priced 10000 [(714,p 0xc92940949c7962948),(2857,p 0x94a47962948),(2858,p 0x25291a294a)] ?_
  decide +kernel

theorem step194420 : Forces 13 101 12 [1,7,0,6,11,0,9,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step412541 : Forces 13 101 15 [1,7,0,6,0,11,9,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step412542 : Forces 13 101 15 [1,7,14,6,0,11,9,4,0,10,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step412543 : Forces 13 101 15 [1,7,0,6,14,11,9,4,0,10,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step412544 : Forces 13 101 15 [1,7,0,6,0,11,9,4,14,10,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step365721 : Forces 13 101 14 [1,7,0,6,0,11,9,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412542⟩, True.intro⟩, step412543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283147 : Forces 13 101 13 [1,7,0,6,0,11,9,4,0,10,2,3] [] Required := by
  refine advance 6 8 ?_ step365721
  decide +kernel

theorem step194421 : Forces 13 101 12 [1,7,0,6,0,11,9,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283147
  decide +kernel

theorem step194422 : Forces 13 101 12 [1,7,0,6,0,0,9,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121811 : Forces 13 101 11 [1,7,0,6,0,0,9,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194419⟩, True.intro⟩, step194420⟩, step194421⟩, True.intro⟩, True.intro⟩, step194422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66485 : Forces 13 101 10 [1,7,0,6,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121807⟩, True.intro⟩, step121808⟩, step121809⟩, True.intro⟩, True.intro⟩, step121810⟩, step121811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121812 : Forces 13 101 11 [1,7,0,6,0,0,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step194423 : Forces 13 101 12 [1,7,10,6,0,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step194424 : Forces 13 101 12 [1,7,10,6,11,0,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step283148 : Forces 13 101 13 [1,7,10,6,0,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283149 : Forces 13 101 13 [1,7,10,6,12,11,0,4,9,0,2,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step283150 : Forces 13 101 13 [1,7,10,6,0,11,12,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step283151 : Forces 13 101 13 [1,7,10,6,0,11,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194425 : Forces 13 101 12 [1,7,10,6,0,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283149⟩, True.intro⟩, step283150⟩, True.intro⟩, True.intro⟩, step283151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194426 : Forces 13 101 12 [1,7,10,6,0,0,11,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step194427 : Forces 13 101 12 [1,7,10,6,0,0,0,4,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121813 : Forces 13 101 11 [1,7,10,6,0,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194424⟩, step194425⟩, step194426⟩, True.intro⟩, True.intro⟩, step194427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194428 : Forces 13 101 12 [1,7,0,6,10,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step283152 : Forces 13 101 13 [1,7,11,6,10,0,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step283153 : Forces 13 101 13 [1,7,11,6,10,12,0,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step283154 : Forces 13 101 13 [1,7,11,6,10,0,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step283155 : Forces 13 101 13 [1,7,11,6,10,0,0,4,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194429 : Forces 13 101 12 [1,7,11,6,10,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283153⟩, step283154⟩, True.intro⟩, True.intro⟩, step283155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283156 : Forces 13 101 13 [1,7,0,6,10,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283157 : Forces 13 101 13 [1,7,12,6,10,11,0,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step283158 : Forces 13 101 13 [1,7,0,6,10,11,12,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step283159 : Forces 13 101 13 [1,7,0,6,10,11,0,4,9,12,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step194430 : Forces 13 101 12 [1,7,0,6,10,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283158⟩, True.intro⟩, True.intro⟩, step283159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283160 : Forces 13 101 13 [1,7,0,6,10,0,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step412545 : Forces 13 101 15 [1,7,12,6,10,0,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412546 : Forces 13 101 15 [1,7,12,6,10,14,11,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step412547 : Forces 13 101 15 [1,7,12,6,10,0,11,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365722 : Forces 13 101 14 [1,7,12,6,10,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283161 : Forces 13 101 13 [1,7,12,6,10,0,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365722
  decide +kernel

theorem step283162 : Forces 13 101 13 [1,7,0,6,10,12,11,4,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step283163 : Forces 13 101 13 [1,7,0,6,10,0,11,4,9,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step194431 : Forces 13 101 12 [1,7,0,6,10,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283161⟩, True.intro⟩, True.intro⟩, step283162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194432 : Forces 13 101 12 [1,7,0,6,10,0,0,4,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121814 : Forces 13 101 11 [1,7,0,6,10,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194429⟩, True.intro⟩, True.intro⟩, step194430⟩, step194431⟩, True.intro⟩, True.intro⟩, step194432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194433 : Forces 13 101 12 [1,7,0,6,0,10,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283164 : Forces 13 101 13 [1,7,11,6,0,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283165 : Forces 13 101 13 [1,7,11,6,12,10,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283166 : Forces 13 101 13 [1,7,11,6,0,10,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step283167 : Forces 13 101 13 [1,7,11,6,0,10,0,4,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194434 : Forces 13 101 12 [1,7,11,6,0,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283165⟩, True.intro⟩, step283166⟩, True.intro⟩, True.intro⟩, step283167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283168 : Forces 13 101 13 [1,7,0,6,11,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283169 : Forces 13 101 13 [1,7,12,6,11,10,0,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step412548 : Forces 13 101 15 [1,7,0,6,11,10,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412549 : Forces 13 101 15 [1,7,14,6,11,10,12,4,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step412550 : Forces 13 101 15 [1,7,0,6,11,10,12,4,9,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step365723 : Forces 13 101 14 [1,7,0,6,11,10,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283170 : Forces 13 101 13 [1,7,0,6,11,10,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365723
  decide +kernel

theorem step283171 : Forces 13 101 13 [1,7,0,6,11,10,0,4,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194435 : Forces 13 101 12 [1,7,0,6,11,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283170⟩, True.intro⟩, True.intro⟩, step283171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283172 : Forces 13 101 13 [1,7,0,6,0,10,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283173 : Forces 13 101 13 [1,7,12,6,0,10,11,4,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step412551 : Forces 13 101 15 [1,7,0,6,12,10,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412552 : Forces 13 101 15 [1,7,14,6,12,10,11,4,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step412553 : Forces 13 101 15 [1,7,0,6,12,10,11,4,9,14,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step365724 : Forces 13 101 14 [1,7,0,6,12,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283174 : Forces 13 101 13 [1,7,0,6,12,10,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365724
  decide +kernel

theorem step283175 : Forces 13 101 13 [1,7,0,6,0,10,11,4,9,12,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step194436 : Forces 13 101 12 [1,7,0,6,0,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283173⟩, True.intro⟩, step283174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194437 : Forces 13 101 12 [1,7,0,6,0,10,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121815 : Forces 13 101 11 [1,7,0,6,0,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194434⟩, True.intro⟩, step194435⟩, True.intro⟩, step194436⟩, True.intro⟩, True.intro⟩, step194437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194438 : Forces 13 101 12 [1,7,0,6,0,0,10,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step283176 : Forces 13 101 13 [1,7,11,6,0,0,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step283177 : Forces 13 101 13 [1,7,11,6,12,0,10,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step435970 : Forces 13 101 16 [1,7,11,6,0,12,10,4,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step445774 : Forces 13 101 17 [1,7,11,6,15,12,10,4,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step445775 : Forces 13 101 17 [1,7,11,6,15,12,10,4,9,16,2,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step435971 : Forces 13 101 16 [1,7,11,6,15,12,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step445774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435972 : Forces 13 101 16 [1,7,11,6,0,12,10,4,9,15,2,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step412554 : Forces 13 101 15 [1,7,11,6,0,12,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step435970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365725 : Forces 13 101 14 [1,7,11,6,0,12,10,4,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412554
  decide +kernel

theorem step283178 : Forces 13 101 13 [1,7,11,6,0,12,10,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365725
  decide +kernel

theorem step283179 : Forces 13 101 13 [1,7,11,6,0,0,10,4,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194439 : Forces 13 101 12 [1,7,11,6,0,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283177⟩, step283178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283180 : Forces 13 101 13 [1,7,0,6,11,0,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step435973 : Forces 13 101 16 [1,7,12,6,11,0,10,4,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step435974 : Forces 13 101 16 [1,7,12,6,11,15,10,4,9,0,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step435975 : Forces 13 101 16 [1,7,12,6,11,0,10,4,9,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step412555 : Forces 13 101 15 [1,7,12,6,11,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step435973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365726 : Forces 13 101 14 [1,7,12,6,11,0,10,4,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412555
  decide +kernel

theorem step283181 : Forces 13 101 13 [1,7,12,6,11,0,10,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365726
  decide +kernel

theorem step283182 : Forces 13 101 13 [1,7,0,6,11,12,10,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step283183 : Forces 13 101 13 [1,7,0,6,11,0,10,4,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194440 : Forces 13 101 12 [1,7,0,6,11,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283181⟩, True.intro⟩, True.intro⟩, step283182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283184 : Forces 13 101 13 [1,7,0,6,0,11,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283185 : Forces 13 101 13 [1,7,12,6,0,11,10,4,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step283186 : Forces 13 101 13 [1,7,0,6,12,11,10,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step283187 : Forces 13 101 13 [1,7,0,6,0,11,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194441 : Forces 13 101 12 [1,7,0,6,0,11,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283185⟩, True.intro⟩, step283186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194442 : Forces 13 101 12 [1,7,0,6,0,0,10,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121816 : Forces 13 101 11 [1,7,0,6,0,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194439⟩, True.intro⟩, step194440⟩, step194441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121817 : Forces 13 101 11 [1,7,0,6,0,0,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step66486 : Forces 13 101 10 [1,7,0,6,0,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121813⟩, True.intro⟩, step121814⟩, step121815⟩, step121816⟩, True.intro⟩, True.intro⟩, step121817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121818 : Forces 13 101 11 [1,7,0,6,0,0,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step121819 : Forces 13 101 11 [1,7,10,6,0,0,0,4,0,9,2,3] [] Required := by
  refine priced 33 [(1,p 0x1931282689a2948),(2,p 0x1725282279a2948),(6,p 0x1325282279a2948),(2,p 0x1325282269a2948)] ?_
  decide +kernel

theorem step283188 : Forces 13 101 13 [1,7,0,6,10,0,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step283189 : Forces 13 101 13 [1,7,12,6,10,0,0,4,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x13252822318c)] ?_
  decide +kernel

theorem step365727 : Forces 13 101 14 [1,7,0,6,10,12,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435976 : Forces 13 101 16 [1,7,13,6,10,12,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435977 : Forces 13 101 16 [1,7,13,6,10,12,15,4,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step435978 : Forces 13 101 16 [1,7,13,6,10,12,0,4,15,9,2,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step412556 : Forces 13 101 15 [1,7,13,6,10,12,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435977⟩, True.intro⟩, step435978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365728 : Forces 13 101 14 [1,7,13,6,10,12,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412556
  decide +kernel

theorem step435979 : Forces 13 101 16 [1,7,0,6,10,12,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435980 : Forces 13 101 16 [1,7,15,6,10,12,13,4,0,9,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step435981 : Forces 13 101 16 [1,7,0,6,10,12,13,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step412557 : Forces 13 101 15 [1,7,0,6,10,12,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365729 : Forces 13 101 14 [1,7,0,6,10,12,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412557
  decide +kernel

theorem step365730 : Forces 13 101 14 [1,7,0,6,10,12,0,4,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step283190 : Forces 13 101 13 [1,7,0,6,10,12,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365729⟩, True.intro⟩, step365730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283191 : Forces 13 101 13 [1,7,0,6,10,0,12,4,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step283192 : Forces 13 101 13 [1,7,0,6,10,0,0,4,12,9,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step194443 : Forces 13 101 12 [1,7,0,6,10,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step283188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283189⟩, True.intro⟩, True.intro⟩, step283190⟩, step283191⟩, True.intro⟩, step283192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121820 : Forces 13 101 11 [1,7,0,6,10,0,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194443
  decide +kernel

theorem step283193 : Forces 13 101 13 [1,7,0,6,0,10,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365731 : Forces 13 101 14 [1,7,12,6,0,10,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step365732 : Forces 13 101 14 [1,7,12,6,13,10,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step435982 : Forces 13 101 16 [1,7,12,6,0,10,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435983 : Forces 13 101 16 [1,7,12,6,15,10,13,4,0,9,2,3] [] Required := by
  refine collision 1 4 4 6 25 ?_
  decide +kernel

theorem step435984 : Forces 13 101 16 [1,7,12,6,0,10,13,4,15,9,2,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step412558 : Forces 13 101 15 [1,7,12,6,0,10,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365733 : Forces 13 101 14 [1,7,12,6,0,10,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412558
  decide +kernel

theorem step365734 : Forces 13 101 14 [1,7,12,6,0,10,0,4,13,9,2,3] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step283194 : Forces 13 101 13 [1,7,12,6,0,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365732⟩, True.intro⟩, step365733⟩, True.intro⟩, step365734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365735 : Forces 13 101 14 [1,7,0,6,12,10,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435985 : Forces 13 101 16 [1,7,13,6,12,10,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435986 : Forces 13 101 16 [1,7,13,6,12,10,15,4,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step435987 : Forces 13 101 16 [1,7,13,6,12,10,0,4,15,9,2,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step412559 : Forces 13 101 15 [1,7,13,6,12,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435986⟩, True.intro⟩, step435987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365736 : Forces 13 101 14 [1,7,13,6,12,10,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412559
  decide +kernel

theorem step435988 : Forces 13 101 16 [1,7,0,6,12,10,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435989 : Forces 13 101 16 [1,7,15,6,12,10,13,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step435990 : Forces 13 101 16 [1,7,0,6,12,10,13,4,15,9,2,3] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step412560 : Forces 13 101 15 [1,7,0,6,12,10,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365737 : Forces 13 101 14 [1,7,0,6,12,10,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412560
  decide +kernel

theorem step365738 : Forces 13 101 14 [1,7,0,6,12,10,0,4,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step283195 : Forces 13 101 13 [1,7,0,6,12,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365737⟩, True.intro⟩, step365738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365739 : Forces 13 101 14 [1,7,0,6,0,10,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step365740 : Forces 13 101 14 [1,7,13,6,0,10,12,4,0,9,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step435991 : Forces 13 101 16 [1,7,0,6,13,10,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435992 : Forces 13 101 16 [1,7,15,6,13,10,12,4,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step435993 : Forces 13 101 16 [1,7,0,6,13,10,12,4,15,9,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step412561 : Forces 13 101 15 [1,7,0,6,13,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365741 : Forces 13 101 14 [1,7,0,6,13,10,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412561
  decide +kernel

theorem step365742 : Forces 13 101 14 [1,7,0,6,0,10,12,4,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step283196 : Forces 13 101 13 [1,7,0,6,0,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365740⟩, True.intro⟩, step365741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283197 : Forces 13 101 13 [1,7,0,6,0,10,0,4,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step194444 : Forces 13 101 12 [1,7,0,6,0,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step283193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283194⟩, True.intro⟩, step283195⟩, True.intro⟩, step283196⟩, True.intro⟩, step283197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121821 : Forces 13 101 11 [1,7,0,6,0,10,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194444
  decide +kernel

theorem step121822 : Forces 13 101 11 [1,7,0,6,0,0,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121823 : Forces 13 101 11 [1,7,0,6,0,0,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66487 : Forces 13 101 10 [1,7,0,6,0,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121819⟩, True.intro⟩, step121820⟩, step121821⟩, step121822⟩, True.intro⟩, step121823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
