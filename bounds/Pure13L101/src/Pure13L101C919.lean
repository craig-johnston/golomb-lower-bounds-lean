import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step128502 : Forces 13 101 11 [1,3,0,0,0,8,6,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step128503 : Forces 13 101 11 [1,3,10,0,0,8,6,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step293659 : Forces 13 101 13 [1,3,0,10,0,8,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step293660 : Forces 13 101 13 [1,3,12,10,0,8,6,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step371952 : Forces 13 101 14 [1,3,0,10,12,8,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371953 : Forces 13 101 14 [1,3,13,10,12,8,6,5,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step436970 : Forces 13 101 16 [1,3,0,10,12,8,6,5,13,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436971 : Forces 13 101 16 [1,3,15,10,12,8,6,5,13,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step436972 : Forces 13 101 16 [1,3,0,10,12,8,6,5,13,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step415541 : Forces 13 101 15 [1,3,0,10,12,8,6,5,13,0,7,2] [] Required := by
  refine splitGap ?_ step436970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371954 : Forces 13 101 14 [1,3,0,10,12,8,6,5,13,0,7,2] [] Required := by
  refine advance 5 7 ?_ step415541
  decide +kernel

theorem step371955 : Forces 13 101 14 [1,3,0,10,12,8,6,5,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step293661 : Forces 13 101 13 [1,3,0,10,12,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step371952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371954⟩, step371955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371956 : Forces 13 101 14 [1,3,0,10,0,8,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371957 : Forces 13 101 14 [1,3,13,10,0,8,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371958 : Forces 13 101 14 [1,3,0,10,13,8,6,5,12,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step436973 : Forces 13 101 16 [1,3,0,10,0,8,6,5,12,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436974 : Forces 13 101 16 [1,3,15,10,0,8,6,5,12,13,7,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step436975 : Forces 13 101 16 [1,3,0,10,15,8,6,5,12,13,7,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step415542 : Forces 13 101 15 [1,3,0,10,0,8,6,5,12,13,7,2] [] Required := by
  refine splitGap ?_ step436973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436974⟩, True.intro⟩, step436975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371959 : Forces 13 101 14 [1,3,0,10,0,8,6,5,12,13,7,2] [] Required := by
  refine advance 5 7 ?_ step415542
  decide +kernel

theorem step293662 : Forces 13 101 13 [1,3,0,10,0,8,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371957⟩, True.intro⟩, step371958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293663 : Forces 13 101 13 [1,3,0,10,0,8,6,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step202979 : Forces 13 101 12 [1,3,0,10,0,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293660⟩, True.intro⟩, step293661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293662⟩, step293663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128504 : Forces 13 101 11 [1,3,0,10,0,8,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202979
  decide +kernel

theorem step293664 : Forces 13 101 13 [1,3,0,0,10,8,6,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step293665 : Forces 13 101 13 [1,3,12,0,10,8,6,5,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step371960 : Forces 13 101 14 [1,3,0,12,10,8,6,5,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371961 : Forces 13 101 14 [1,3,13,12,10,8,6,5,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step371962 : Forces 13 101 14 [1,3,0,12,10,8,6,5,13,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step371963 : Forces 13 101 14 [1,3,0,12,10,8,6,5,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step293666 : Forces 13 101 13 [1,3,0,12,10,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step371960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371962⟩, step371963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371964 : Forces 13 101 14 [1,3,0,0,10,8,6,5,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371965 : Forces 13 101 14 [1,3,13,0,10,8,6,5,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371966 : Forces 13 101 14 [1,3,0,13,10,8,6,5,12,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step371967 : Forces 13 101 14 [1,3,0,0,10,8,6,5,12,13,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step293667 : Forces 13 101 13 [1,3,0,0,10,8,6,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step371964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371965⟩, step371966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293668 : Forces 13 101 13 [1,3,0,0,10,8,6,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step202980 : Forces 13 101 12 [1,3,0,0,10,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293665⟩, step293666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293667⟩, step293668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128505 : Forces 13 101 11 [1,3,0,0,10,8,6,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202980
  decide +kernel

theorem step293669 : Forces 13 101 13 [1,3,0,0,0,8,6,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step293670 : Forces 13 101 13 [1,3,12,0,0,8,6,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step371968 : Forces 13 101 14 [1,3,0,12,0,8,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371969 : Forces 13 101 14 [1,3,13,12,0,8,6,5,10,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step371970 : Forces 13 101 14 [1,3,0,12,13,8,6,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step371971 : Forces 13 101 14 [1,3,0,12,0,8,6,5,10,13,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step293671 : Forces 13 101 13 [1,3,0,12,0,8,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371969⟩, True.intro⟩, step371970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371972 : Forces 13 101 14 [1,3,0,0,12,8,6,5,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371973 : Forces 13 101 14 [1,3,13,0,12,8,6,5,10,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x314a122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step446090 : Forces 13 101 17 [1,3,0,13,12,8,6,5,10,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step446091 : Forces 13 101 17 [1,3,16,13,12,8,6,5,10,0,7,2] [] Required := by
  refine collision 2 4 5 9 29 ?_
  decide +kernel

theorem step446092 : Forces 13 101 17 [1,3,0,13,12,8,6,5,10,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step436976 : Forces 13 101 16 [1,3,0,13,12,8,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step446090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415543 : Forces 13 101 15 [1,3,0,13,12,8,6,5,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step436976
  decide +kernel

theorem step371974 : Forces 13 101 14 [1,3,0,13,12,8,6,5,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step415543
  decide +kernel

theorem step371975 : Forces 13 101 14 [1,3,0,0,12,8,6,5,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step293672 : Forces 13 101 13 [1,3,0,0,12,8,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step371972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371973⟩, step371974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293673 : Forces 13 101 13 [1,3,0,0,0,8,6,5,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step202981 : Forces 13 101 12 [1,3,0,0,0,8,6,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293670⟩, step293671⟩, step293672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128506 : Forces 13 101 11 [1,3,0,0,0,8,6,5,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202981
  decide +kernel

theorem step128507 : Forces 13 101 11 [1,3,0,0,0,8,6,5,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step70742 : Forces 13 101 10 [1,3,0,0,0,8,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128503⟩, step128504⟩, step128505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128506⟩, step128507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32976 : Forces 13 101 9 [1,3,0,0,0,8,6,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70742
  decide +kernel

theorem step128508 : Forces 13 101 11 [1,3,0,0,0,0,6,5,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step128509 : Forces 13 101 11 [1,3,10,0,0,0,6,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step293674 : Forces 13 101 13 [1,3,0,10,0,0,6,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step293675 : Forces 13 101 13 [1,3,12,10,0,0,6,5,8,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e4d118a40a51852882942),(4,p 0x294a1e294a)] ?_
  decide +kernel

theorem step415544 : Forces 13 101 15 [1,3,0,10,12,0,6,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step436977 : Forces 13 101 16 [1,3,14,10,12,0,6,5,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436978 : Forces 13 101 16 [1,3,14,10,12,15,6,5,8,0,7,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step436979 : Forces 13 101 16 [1,3,14,10,12,0,6,5,8,15,7,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step415545 : Forces 13 101 15 [1,3,14,10,12,0,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step436977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436980 : Forces 13 101 16 [1,3,0,10,12,14,6,5,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436981 : Forces 13 101 16 [1,3,15,10,12,14,6,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436982 : Forces 13 101 16 [1,3,0,10,12,14,6,5,8,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step415546 : Forces 13 101 15 [1,3,0,10,12,14,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step436980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415547 : Forces 13 101 15 [1,3,0,10,12,0,6,5,8,14,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step371976 : Forces 13 101 14 [1,3,0,10,12,0,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step415544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415545⟩, True.intro⟩, True.intro⟩, step415546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293676 : Forces 13 101 13 [1,3,0,10,12,0,6,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371976
  decide +kernel

theorem step415548 : Forces 13 101 15 [1,3,0,10,0,12,6,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415549 : Forces 13 101 15 [1,3,14,10,0,12,6,5,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step436983 : Forces 13 101 16 [1,3,0,10,14,12,6,5,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436984 : Forces 13 101 16 [1,3,15,10,14,12,6,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436985 : Forces 13 101 16 [1,3,0,10,14,12,6,5,8,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step415550 : Forces 13 101 15 [1,3,0,10,14,12,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step436983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415551 : Forces 13 101 15 [1,3,0,10,0,12,6,5,8,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step371977 : Forces 13 101 14 [1,3,0,10,0,12,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step415548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415549⟩, True.intro⟩, step415550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293677 : Forces 13 101 13 [1,3,0,10,0,12,6,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371977
  decide +kernel

theorem step293678 : Forces 13 101 13 [1,3,0,10,0,0,6,5,8,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step202982 : Forces 13 101 12 [1,3,0,10,0,0,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293675⟩, True.intro⟩, step293676⟩, step293677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128510 : Forces 13 101 11 [1,3,0,10,0,0,6,5,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202982
  decide +kernel

theorem step293679 : Forces 13 101 13 [1,3,0,0,10,0,6,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step293680 : Forces 13 101 13 [1,3,12,0,10,0,6,5,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step415552 : Forces 13 101 15 [1,3,0,12,10,0,6,5,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step436986 : Forces 13 101 16 [1,3,14,12,10,0,6,5,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436987 : Forces 13 101 16 [1,3,14,12,10,15,6,5,8,0,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step436988 : Forces 13 101 16 [1,3,14,12,10,0,6,5,8,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step415553 : Forces 13 101 15 [1,3,14,12,10,0,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step436986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415554 : Forces 13 101 15 [1,3,0,12,10,14,6,5,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e2c518828c2)] ?_
  decide +kernel

theorem step415555 : Forces 13 101 15 [1,3,0,12,10,0,6,5,8,14,7,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step371978 : Forces 13 101 14 [1,3,0,12,10,0,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step415552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415553⟩, True.intro⟩, True.intro⟩, step415554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293681 : Forces 13 101 13 [1,3,0,12,10,0,6,5,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step371978
  decide +kernel

theorem step293682 : Forces 13 101 13 [1,3,0,0,10,12,6,5,8,0,7,2] [] Required := by
  refine priced 25 [(2,p 0x326292314818a38f2c518828c2),(1,p 0x14a5091c318818c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step293683 : Forces 13 101 13 [1,3,0,0,10,0,6,5,8,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step202983 : Forces 13 101 12 [1,3,0,0,10,0,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293680⟩, step293681⟩, True.intro⟩, step293682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128511 : Forces 13 101 11 [1,3,0,0,10,0,6,5,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step202983
  decide +kernel

theorem step128512 : Forces 13 101 11 [1,3,0,0,0,10,6,5,8,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520528e44d24418820c2),(1667,p 0x52942c91c318818c2),(3333,p 0x162108)] ?_
  decide +kernel

theorem step128513 : Forces 13 101 11 [1,3,0,0,0,0,6,5,8,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step70743 : Forces 13 101 10 [1,3,0,0,0,0,6,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step128508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128509⟩, step128510⟩, step128511⟩, step128512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32977 : Forces 13 101 9 [1,3,0,0,0,0,6,5,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70743
  decide +kernel

theorem step128514 : Forces 13 101 11 [1,3,0,0,0,0,6,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step128515 : Forces 13 101 11 [1,3,10,0,0,0,6,5,0,8,7,2] [] Required := by
  refine priced 9999 [(769,p 0xc98940a49c8a268a41852082902),(2308,p 0x94a47962108)] ?_
  decide +kernel

theorem step293684 : Forces 13 101 13 [1,3,0,10,0,0,6,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step293685 : Forces 13 101 13 [1,3,12,10,0,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371979 : Forces 13 101 14 [1,3,0,10,12,0,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371980 : Forces 13 101 14 [1,3,13,10,12,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415556 : Forces 13 101 15 [1,3,0,10,12,13,6,5,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415557 : Forces 13 101 15 [1,3,14,10,12,13,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415558 : Forces 13 101 15 [1,3,0,10,12,13,6,5,14,8,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step371981 : Forces 13 101 14 [1,3,0,10,12,13,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step415556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371982 : Forces 13 101 14 [1,3,0,10,12,0,6,5,13,8,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step293686 : Forces 13 101 13 [1,3,0,10,12,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step371979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371980⟩, True.intro⟩, True.intro⟩, step371981⟩, True.intro⟩, True.intro⟩, step371982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371983 : Forces 13 101 14 [1,3,0,10,0,12,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371984 : Forces 13 101 14 [1,3,13,10,0,12,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371985 : Forces 13 101 14 [1,3,0,10,13,12,6,5,0,8,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step371986 : Forces 13 101 14 [1,3,0,10,0,12,6,5,13,8,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step293687 : Forces 13 101 13 [1,3,0,10,0,12,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step371983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371984⟩, True.intro⟩, step371985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293688 : Forces 13 101 13 [1,3,0,10,0,0,6,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202984 : Forces 13 101 12 [1,3,0,10,0,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step293684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293685⟩, True.intro⟩, step293686⟩, step293687⟩, True.intro⟩, True.intro⟩, step293688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128516 : Forces 13 101 11 [1,3,0,10,0,0,6,5,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step202984
  decide +kernel

theorem step293689 : Forces 13 101 13 [1,3,0,0,10,0,6,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step293690 : Forces 13 101 13 [1,3,12,0,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371987 : Forces 13 101 14 [1,3,0,12,10,0,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371988 : Forces 13 101 14 [1,3,13,12,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415559 : Forces 13 101 15 [1,3,0,12,10,13,6,5,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415560 : Forces 13 101 15 [1,3,14,12,10,13,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415561 : Forces 13 101 15 [1,3,0,12,10,13,6,5,14,8,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step371989 : Forces 13 101 14 [1,3,0,12,10,13,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step415559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371990 : Forces 13 101 14 [1,3,0,12,10,0,6,5,13,8,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step293691 : Forces 13 101 13 [1,3,0,12,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step371987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371988⟩, True.intro⟩, True.intro⟩, step371989⟩, True.intro⟩, True.intro⟩, step371990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371991 : Forces 13 101 14 [1,3,0,0,10,12,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step371992 : Forces 13 101 14 [1,3,13,0,10,12,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371993 : Forces 13 101 14 [1,3,0,13,10,12,6,5,0,8,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step371994 : Forces 13 101 14 [1,3,0,0,10,12,6,5,13,8,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step293692 : Forces 13 101 13 [1,3,0,0,10,12,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step371991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371992⟩, step371993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293693 : Forces 13 101 13 [1,3,0,0,10,0,6,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202985 : Forces 13 101 12 [1,3,0,0,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step293689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293690⟩, step293691⟩, True.intro⟩, step293692⟩, True.intro⟩, True.intro⟩, step293693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128517 : Forces 13 101 11 [1,3,0,0,10,0,6,5,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step202985
  decide +kernel

theorem step293694 : Forces 13 101 13 [1,3,0,0,0,10,6,5,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step293695 : Forces 13 101 13 [1,3,12,0,0,10,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step371995 : Forces 13 101 14 [1,3,0,12,0,10,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371996 : Forces 13 101 14 [1,3,13,12,0,10,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415562 : Forces 13 101 15 [1,3,0,12,13,10,6,5,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415563 : Forces 13 101 15 [1,3,14,12,13,10,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415564 : Forces 13 101 15 [1,3,0,12,13,10,6,5,14,8,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step371997 : Forces 13 101 14 [1,3,0,12,13,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step415562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371998 : Forces 13 101 14 [1,3,0,12,0,10,6,5,13,8,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step293696 : Forces 13 101 13 [1,3,0,12,0,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step371995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371996⟩, True.intro⟩, step371997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371999 : Forces 13 101 14 [1,3,0,0,12,10,6,5,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step372000 : Forces 13 101 14 [1,3,13,0,12,10,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415565 : Forces 13 101 15 [1,3,0,13,12,10,6,5,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415566 : Forces 13 101 15 [1,3,14,13,12,10,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415567 : Forces 13 101 15 [1,3,0,13,12,10,6,5,14,8,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step372001 : Forces 13 101 14 [1,3,0,13,12,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step415565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372002 : Forces 13 101 14 [1,3,0,0,12,10,6,5,13,8,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step293697 : Forces 13 101 13 [1,3,0,0,12,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step371999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372000⟩, step372001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293698 : Forces 13 101 13 [1,3,0,0,0,10,6,5,12,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step202986 : Forces 13 101 12 [1,3,0,0,0,10,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step293694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293695⟩, step293696⟩, step293697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128518 : Forces 13 101 11 [1,3,0,0,0,10,6,5,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step202986
  decide +kernel

theorem step128519 : Forces 13 101 11 [1,3,0,0,0,0,6,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70744 : Forces 13 101 10 [1,3,0,0,0,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step128514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128515⟩, step128516⟩, step128517⟩, step128518⟩, True.intro⟩, True.intro⟩, step128519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32978 : Forces 13 101 9 [1,3,0,0,0,0,6,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step70744
  decide +kernel

theorem step14611 : Forces 13 101 8 [1,3,0,0,0,0,0,5,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step14612 : Forces 13 101 8 [1,3,7,0,0,0,0,5,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step32979 : Forces 13 101 9 [1,3,0,7,0,0,0,5,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step32980 : Forces 13 101 9 [1,3,8,7,0,0,0,5,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step32981 : Forces 13 101 9 [1,3,0,7,8,0,0,5,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step70745 : Forces 13 101 10 [1,3,0,7,0,8,0,5,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70746 : Forces 13 101 10 [1,3,9,7,0,8,0,5,6,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step70747 : Forces 13 101 10 [1,3,0,7,9,8,0,5,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70748 : Forces 13 101 10 [1,3,0,7,0,8,9,5,6,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70749 : Forces 13 101 10 [1,3,0,7,0,8,0,5,6,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step70750 : Forces 13 101 10 [1,3,0,7,0,8,0,5,6,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step32982 : Forces 13 101 9 [1,3,0,7,0,8,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step70745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70746⟩, True.intro⟩, step70747⟩, True.intro⟩, step70748⟩, True.intro⟩, True.intro⟩, step70749⟩, step70750⟩, True.intro⟩
  decide +kernel

theorem step70751 : Forces 13 101 10 [1,3,0,7,0,0,8,5,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step70752 : Forces 13 101 10 [1,3,9,7,0,0,8,5,6,0,0,2] [] Required := by
  refine collision 1 4 6 9 19 ?_
  decide +kernel

theorem step70753 : Forces 13 101 10 [1,3,0,7,9,0,8,5,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step70754 : Forces 13 101 10 [1,3,0,7,0,9,8,5,6,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70755 : Forces 13 101 10 [1,3,0,7,0,0,8,5,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step70756 : Forces 13 101 10 [1,3,0,7,0,0,8,5,6,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step32983 : Forces 13 101 9 [1,3,0,7,0,0,8,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step70751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70752⟩, True.intro⟩, step70753⟩, step70754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70755⟩, step70756⟩, True.intro⟩
  decide +kernel

theorem step32984 : Forces 13 101 9 [1,3,0,7,0,0,0,5,6,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step70757 : Forces 13 101 10 [1,3,0,7,0,0,0,5,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step70758 : Forces 13 101 10 [1,3,9,7,0,0,0,5,6,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a4134cd18a40a51852882942),(2500,p 0xa52889a294a)] ?_
  decide +kernel

theorem step293699 : Forces 13 101 13 [1,3,0,7,9,0,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step293700 : Forces 13 101 13 [1,3,12,7,9,0,0,5,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step372003 : Forces 13 101 14 [1,3,0,7,9,12,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372004 : Forces 13 101 14 [1,3,13,7,9,12,0,5,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step415568 : Forces 13 101 15 [1,3,0,7,9,12,13,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415569 : Forces 13 101 15 [1,3,14,7,9,12,13,5,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step415570 : Forces 13 101 15 [1,3,0,7,9,12,13,5,6,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step372005 : Forces 13 101 14 [1,3,0,7,9,12,13,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372006 : Forces 13 101 14 [1,3,0,7,9,12,0,5,6,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step293701 : Forces 13 101 13 [1,3,0,7,9,12,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372005⟩, True.intro⟩, True.intro⟩, step372006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372007 : Forces 13 101 14 [1,3,0,7,9,0,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372008 : Forces 13 101 14 [1,3,13,7,9,0,12,5,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step415571 : Forces 13 101 15 [1,3,0,7,9,13,12,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415572 : Forces 13 101 15 [1,3,14,7,9,13,12,5,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415573 : Forces 13 101 15 [1,3,0,7,9,13,12,5,6,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step372009 : Forces 13 101 14 [1,3,0,7,9,13,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372010 : Forces 13 101 14 [1,3,0,7,9,0,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293702 : Forces 13 101 13 [1,3,0,7,9,0,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372008⟩, True.intro⟩, True.intro⟩, step372009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293703 : Forces 13 101 13 [1,3,0,7,9,0,0,5,6,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731431882c518828c2)] ?_
  decide +kernel

theorem step202987 : Forces 13 101 12 [1,3,0,7,9,0,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293700⟩, True.intro⟩, True.intro⟩, step293701⟩, step293702⟩, True.intro⟩, True.intro⟩, step293703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128520 : Forces 13 101 11 [1,3,0,7,9,0,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202987
  decide +kernel

theorem step70759 : Forces 13 101 10 [1,3,0,7,9,0,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128520
  decide +kernel

theorem step293704 : Forces 13 101 13 [1,3,0,7,0,9,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372011 : Forces 13 101 14 [1,3,12,7,0,9,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step372012 : Forces 13 101 14 [1,3,12,7,13,9,0,5,6,0,8,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step372013 : Forces 13 101 14 [1,3,12,7,0,9,13,5,6,0,8,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step372014 : Forces 13 101 14 [1,3,12,7,0,9,0,5,6,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step293705 : Forces 13 101 13 [1,3,12,7,0,9,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372012⟩, True.intro⟩, step372013⟩, True.intro⟩, True.intro⟩, step372014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372015 : Forces 13 101 14 [1,3,0,7,12,9,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415574 : Forces 13 101 15 [1,3,13,7,12,9,0,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415575 : Forces 13 101 15 [1,3,13,7,12,9,14,5,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step415576 : Forces 13 101 15 [1,3,13,7,12,9,0,5,6,14,8,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step372016 : Forces 13 101 14 [1,3,13,7,12,9,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415575⟩, True.intro⟩, True.intro⟩, step415576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415577 : Forces 13 101 15 [1,3,0,7,12,9,13,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415578 : Forces 13 101 15 [1,3,14,7,12,9,13,5,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step415579 : Forces 13 101 15 [1,3,0,7,12,9,13,5,6,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step372017 : Forces 13 101 14 [1,3,0,7,12,9,13,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372018 : Forces 13 101 14 [1,3,0,7,12,9,0,5,6,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step293706 : Forces 13 101 13 [1,3,0,7,12,9,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372017⟩, True.intro⟩, True.intro⟩, step372018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372019 : Forces 13 101 14 [1,3,0,7,0,9,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372020 : Forces 13 101 14 [1,3,13,7,0,9,12,5,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step415580 : Forces 13 101 15 [1,3,0,7,13,9,12,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415581 : Forces 13 101 15 [1,3,14,7,13,9,12,5,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415582 : Forces 13 101 15 [1,3,0,7,13,9,12,5,6,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step372021 : Forces 13 101 14 [1,3,0,7,13,9,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372022 : Forces 13 101 14 [1,3,0,7,0,9,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293707 : Forces 13 101 13 [1,3,0,7,0,9,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372020⟩, True.intro⟩, step372021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293708 : Forces 13 101 13 [1,3,0,7,0,9,0,5,6,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step202988 : Forces 13 101 12 [1,3,0,7,0,9,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293705⟩, True.intro⟩, step293706⟩, True.intro⟩, step293707⟩, True.intro⟩, True.intro⟩, step293708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128521 : Forces 13 101 11 [1,3,0,7,0,9,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202988
  decide +kernel

theorem step70760 : Forces 13 101 10 [1,3,0,7,0,9,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128521
  decide +kernel

theorem step293709 : Forces 13 101 13 [1,3,0,7,0,0,9,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step293710 : Forces 13 101 13 [1,3,12,7,0,0,9,5,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step372023 : Forces 13 101 14 [1,3,0,7,12,0,9,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372024 : Forces 13 101 14 [1,3,13,7,12,0,9,5,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step436989 : Forces 13 101 16 [1,3,0,7,12,13,9,5,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436990 : Forces 13 101 16 [1,3,15,7,12,13,9,5,6,0,8,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step436991 : Forces 13 101 16 [1,3,0,7,12,13,9,5,6,15,8,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step415583 : Forces 13 101 15 [1,3,0,7,12,13,9,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step436989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372025 : Forces 13 101 14 [1,3,0,7,12,13,9,5,6,0,8,2] [] Required := by
  refine advance 6 8 ?_ step415583
  decide +kernel

theorem step372026 : Forces 13 101 14 [1,3,0,7,12,0,9,5,6,13,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step293711 : Forces 13 101 13 [1,3,0,7,12,0,9,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372024⟩, True.intro⟩, True.intro⟩, step372025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372027 : Forces 13 101 14 [1,3,0,7,0,12,9,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372028 : Forces 13 101 14 [1,3,13,7,0,12,9,5,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step372029 : Forces 13 101 14 [1,3,0,7,13,12,9,5,6,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step372030 : Forces 13 101 14 [1,3,0,7,0,12,9,5,6,13,8,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step293712 : Forces 13 101 13 [1,3,0,7,0,12,9,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372028⟩, True.intro⟩, step372029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293713 : Forces 13 101 13 [1,3,0,7,0,0,9,5,6,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step202989 : Forces 13 101 12 [1,3,0,7,0,0,9,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293710⟩, True.intro⟩, step293711⟩, step293712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128522 : Forces 13 101 11 [1,3,0,7,0,0,9,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202989
  decide +kernel

theorem step70761 : Forces 13 101 10 [1,3,0,7,0,0,9,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128522
  decide +kernel

theorem step70762 : Forces 13 101 10 [1,3,0,7,0,0,0,5,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step32985 : Forces 13 101 9 [1,3,0,7,0,0,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step70757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70758⟩, True.intro⟩, step70759⟩, step70760⟩, step70761⟩, True.intro⟩, True.intro⟩, step70762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14613 : Forces 13 101 8 [1,3,0,7,0,0,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step32979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32980⟩, True.intro⟩, step32981⟩, step32982⟩, step32983⟩, True.intro⟩, True.intro⟩, step32984⟩, step32985⟩, True.intro⟩
  decide +kernel

end Pure13L101
