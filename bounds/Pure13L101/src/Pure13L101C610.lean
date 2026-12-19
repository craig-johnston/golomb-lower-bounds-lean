import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63760 : Forces 13 101 10 [1,7,0,5,0,0,3,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step63761 : Forces 13 101 10 [1,7,9,5,0,0,3,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step117673 : Forces 13 101 11 [1,7,0,5,9,0,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step117674 : Forces 13 101 11 [1,7,10,5,9,0,3,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117675 : Forces 13 101 11 [1,7,0,5,9,10,3,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step187634 : Forces 13 101 12 [1,7,0,5,9,0,3,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step187635 : Forces 13 101 12 [1,7,11,5,9,0,3,10,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step187636 : Forces 13 101 12 [1,7,0,5,9,11,3,10,0,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step187637 : Forces 13 101 12 [1,7,0,5,9,0,3,10,11,0,2,4] [] Required := by
  refine priced 10003 [(175,p 0xc98a48c520628e4c8314418834518828c2),(351,p 0xc98a48c5205a8e4c8314418834518828c2),(176,p 0xc98a48c5205a8e4c831441882c518828c2),(351,p 0x32629244731439882c518828c2)] ?_
  decide +kernel

theorem step187638 : Forces 13 101 12 [1,7,0,5,9,0,3,10,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117676 : Forces 13 101 11 [1,7,0,5,9,0,3,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step187634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187635⟩, True.intro⟩, True.intro⟩, step187636⟩, True.intro⟩, True.intro⟩, step187637⟩, step187638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187639 : Forces 13 101 12 [1,7,0,5,9,0,3,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187640 : Forces 13 101 12 [1,7,11,5,9,0,3,0,10,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step187641 : Forces 13 101 12 [1,7,0,5,9,11,3,0,10,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step187642 : Forces 13 101 12 [1,7,0,5,9,0,3,11,10,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step275639 : Forces 13 101 13 [1,7,0,5,9,0,3,0,10,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step275640 : Forces 13 101 13 [1,7,12,5,9,0,3,0,10,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step275641 : Forces 13 101 13 [1,7,0,5,9,12,3,0,10,11,2,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step275642 : Forces 13 101 13 [1,7,0,5,9,0,3,12,10,11,2,4] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step187643 : Forces 13 101 12 [1,7,0,5,9,0,3,0,10,11,2,4] [] Required := by
  refine splitGap ?_ step275639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275640⟩, True.intro⟩, True.intro⟩, step275641⟩, True.intro⟩, step275642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117677 : Forces 13 101 11 [1,7,0,5,9,0,3,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step187639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187640⟩, True.intro⟩, True.intro⟩, step187641⟩, True.intro⟩, step187642⟩, True.intro⟩, step187643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187644 : Forces 13 101 12 [1,7,0,5,9,0,3,0,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187645 : Forces 13 101 12 [1,7,11,5,9,0,3,0,0,10,2,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step187646 : Forces 13 101 12 [1,7,0,5,9,11,3,0,0,10,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step187647 : Forces 13 101 12 [1,7,0,5,9,0,3,11,0,10,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step361311 : Forces 13 101 14 [1,7,0,5,9,0,3,0,11,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step361312 : Forces 13 101 14 [1,7,13,5,9,0,3,0,11,10,2,4] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step361313 : Forces 13 101 14 [1,7,0,5,9,13,3,0,11,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step361314 : Forces 13 101 14 [1,7,0,5,9,0,3,13,11,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step275643 : Forces 13 101 13 [1,7,0,5,9,0,3,0,11,10,2,4] [] Required := by
  refine splitGap ?_ step361311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361312⟩, True.intro⟩, True.intro⟩, step361313⟩, True.intro⟩, step361314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187648 : Forces 13 101 12 [1,7,0,5,9,0,3,0,11,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275643
  decide +kernel

theorem step117678 : Forces 13 101 11 [1,7,0,5,9,0,3,0,0,10,2,4] [] Required := by
  refine splitGap ?_ step187644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187645⟩, True.intro⟩, True.intro⟩, step187646⟩, True.intro⟩, step187647⟩, step187648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63762 : Forces 13 101 10 [1,7,0,5,9,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117674⟩, True.intro⟩, True.intro⟩, step117675⟩, True.intro⟩, step117676⟩, step117677⟩, step117678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117679 : Forces 13 101 11 [1,7,0,5,0,9,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step117680 : Forces 13 101 11 [1,7,10,5,0,9,3,0,0,0,2,4] [] Required := by
  refine priced 10000 [(435,p 0x6594c941c4a0c3c72902946),(435,p 0x32ca64a0e21061e3148),(434,p 0x32ba64a0e21061e3148),(870,p 0x194d321071a2948),(435,p 0x264210)] ?_
  decide +kernel

theorem step117681 : Forces 13 101 11 [1,7,0,5,10,9,3,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step187649 : Forces 13 101 12 [1,7,0,5,0,9,3,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187650 : Forces 13 101 12 [1,7,11,5,0,9,3,10,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step187651 : Forces 13 101 12 [1,7,0,5,11,9,3,10,0,0,2,4] [] Required := by
  refine priced 10000 [(690,p 0x32c98940b49c4a4c3c518828c2),(344,p 0x195c94a04a4e2c418820c2),(345,p 0x5a94)] ?_
  decide +kernel

theorem step410084 : Forces 13 101 15 [1,7,0,5,0,9,3,10,11,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step410085 : Forces 13 101 15 [1,7,14,5,0,9,3,10,11,0,2,4] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step410086 : Forces 13 101 15 [1,7,0,5,14,9,3,10,11,0,2,4] [] Required := by
  refine priced 10003 [(370,p 0x19314918a40c51c5a8c44718838c2),(371,p 0x19314918a40c51c528c3c518828c2)] ?_
  decide +kernel

theorem step410087 : Forces 13 101 15 [1,7,0,5,0,9,3,10,11,14,2,4] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step361315 : Forces 13 101 14 [1,7,0,5,0,9,3,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step410084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410085⟩, True.intro⟩, step410086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275644 : Forces 13 101 13 [1,7,0,5,0,9,3,10,11,0,2,4] [] Required := by
  refine advance 6 8 ?_ step361315
  decide +kernel

theorem step187652 : Forces 13 101 12 [1,7,0,5,0,9,3,10,11,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275644
  decide +kernel

theorem step187653 : Forces 13 101 12 [1,7,0,5,0,9,3,10,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117682 : Forces 13 101 11 [1,7,0,5,0,9,3,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step187649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187650⟩, True.intro⟩, step187651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187652⟩, step187653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117683 : Forces 13 101 11 [1,7,0,5,0,9,3,0,10,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step117684 : Forces 13 101 11 [1,7,0,5,0,9,3,0,0,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63763 : Forces 13 101 10 [1,7,0,5,0,9,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117680⟩, True.intro⟩, step117681⟩, True.intro⟩, True.intro⟩, step117682⟩, step117683⟩, step117684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117685 : Forces 13 101 11 [1,7,0,5,0,0,3,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step117686 : Forces 13 101 11 [1,7,10,5,0,0,3,9,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x1964c4a05a4e4cf1ca40a51852882942),(2,p 0x65725281293913452902946),(7,p 0x65325281293913452902946),(2,p 0x32992940949c8962948),(1,p 0x5c94a4294a)] ?_
  decide +kernel

theorem step187654 : Forces 13 101 12 [1,7,0,5,10,0,3,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step187655 : Forces 13 101 12 [1,7,11,5,10,0,3,9,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271e318a)] ?_
  decide +kernel

theorem step187656 : Forces 13 101 12 [1,7,0,5,10,11,3,9,0,0,2,4] [] Required := by
  refine priced 10000 [(690,p 0x32c98940b49c4a4c3c518828c2),(344,p 0x195c94a04a4e2c418820c2),(345,p 0x5a94)] ?_
  decide +kernel

theorem step187657 : Forces 13 101 12 [1,7,0,5,10,0,3,9,11,0,2,4] [] Required := by
  refine priced 10003 [(175,p 0xc98a48c520628e4c8314418834518828c2),(351,p 0xc98a48c5205a8e4c8314418834518828c2),(176,p 0xc98a48c5205a8e4c831441882c518828c2),(351,p 0x32629244731439882c518828c2)] ?_
  decide +kernel

theorem step410088 : Forces 13 101 15 [1,7,0,5,10,0,3,9,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step445437 : Forces 13 101 17 [1,7,14,5,10,0,3,9,0,11,2,4] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445438 : Forces 13 101 17 [1,7,14,5,10,16,3,9,0,11,2,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step445439 : Forces 13 101 17 [1,7,14,5,10,0,3,9,16,11,2,4] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step434826 : Forces 13 101 16 [1,7,14,5,10,0,3,9,0,11,2,4] [] Required := by
  refine splitGap ?_ step445437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445438⟩, True.intro⟩, True.intro⟩, step445439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410089 : Forces 13 101 15 [1,7,14,5,10,0,3,9,0,11,2,4] [] Required := by
  refine advance 3 5 ?_ step434826
  decide +kernel

theorem step410090 : Forces 13 101 15 [1,7,0,5,10,14,3,9,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step410091 : Forces 13 101 15 [1,7,0,5,10,0,3,9,14,11,2,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step361316 : Forces 13 101 14 [1,7,0,5,10,0,3,9,0,11,2,4] [] Required := by
  refine splitGap ?_ step410088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410089⟩, True.intro⟩, True.intro⟩, step410090⟩, True.intro⟩, True.intro⟩, step410091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275645 : Forces 13 101 13 [1,7,0,5,10,0,3,9,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361316
  decide +kernel

theorem step187658 : Forces 13 101 12 [1,7,0,5,10,0,3,9,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step275645
  decide +kernel

theorem step117687 : Forces 13 101 11 [1,7,0,5,10,0,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step187654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187655⟩, True.intro⟩, True.intro⟩, step187656⟩, True.intro⟩, True.intro⟩, step187657⟩, step187658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187659 : Forces 13 101 12 [1,7,0,5,0,10,3,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187660 : Forces 13 101 12 [1,7,11,5,0,10,3,9,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step187661 : Forces 13 101 12 [1,7,0,5,11,10,3,9,0,0,2,4] [] Required := by
  refine priced 10000 [(690,p 0x32c98940b49c4a4c3c518828c2),(344,p 0x195c94a04a4e2c418820c2),(345,p 0x5a94)] ?_
  decide +kernel

theorem step410092 : Forces 13 101 15 [1,7,0,5,0,10,3,9,11,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step410093 : Forces 13 101 15 [1,7,14,5,0,10,3,9,11,0,2,4] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step410094 : Forces 13 101 15 [1,7,0,5,14,10,3,9,11,0,2,4] [] Required := by
  refine priced 10003 [(370,p 0x19314918a40c51c5a8c44718838c2),(371,p 0x19314918a40c51c528c3c518828c2)] ?_
  decide +kernel

theorem step410095 : Forces 13 101 15 [1,7,0,5,0,10,3,9,11,14,2,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step361317 : Forces 13 101 14 [1,7,0,5,0,10,3,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step410092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410093⟩, True.intro⟩, step410094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275646 : Forces 13 101 13 [1,7,0,5,0,10,3,9,11,0,2,4] [] Required := by
  refine advance 5 7 ?_ step361317
  decide +kernel

theorem step187662 : Forces 13 101 12 [1,7,0,5,0,10,3,9,11,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275646
  decide +kernel

theorem step187663 : Forces 13 101 12 [1,7,0,5,0,10,3,9,0,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117688 : Forces 13 101 11 [1,7,0,5,0,10,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step187659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187660⟩, True.intro⟩, step187661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187662⟩, step187663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187664 : Forces 13 101 12 [1,7,0,5,0,0,3,9,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step187665 : Forces 13 101 12 [1,7,11,5,0,0,3,9,10,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step187666 : Forces 13 101 12 [1,7,0,5,11,0,3,9,10,0,2,4] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441883c518828c2),(277,p 0xc98a48c520628e4c831441882c518828c2),(1389,p 0x18c6)] ?_
  decide +kernel

theorem step361318 : Forces 13 101 14 [1,7,0,5,0,11,3,9,10,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step434827 : Forces 13 101 16 [1,7,13,5,0,11,3,9,10,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step434828 : Forces 13 101 16 [1,7,13,5,15,11,3,9,10,0,2,4] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step434829 : Forces 13 101 16 [1,7,13,5,0,11,3,9,10,15,2,4] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step410096 : Forces 13 101 15 [1,7,13,5,0,11,3,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step434827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361319 : Forces 13 101 14 [1,7,13,5,0,11,3,9,10,0,2,4] [] Required := by
  refine advance 5 7 ?_ step410096
  decide +kernel

theorem step361320 : Forces 13 101 14 [1,7,0,5,13,11,3,9,10,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step361321 : Forces 13 101 14 [1,7,0,5,0,11,3,9,10,13,2,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step275647 : Forces 13 101 13 [1,7,0,5,0,11,3,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step361318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361319⟩, True.intro⟩, step361320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187667 : Forces 13 101 12 [1,7,0,5,0,11,3,9,10,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275647
  decide +kernel

theorem step187668 : Forces 13 101 12 [1,7,0,5,0,0,3,9,10,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step117689 : Forces 13 101 11 [1,7,0,5,0,0,3,9,10,0,2,4] [] Required := by
  refine splitGap ?_ step187664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187665⟩, True.intro⟩, step187666⟩, step187667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117690 : Forces 13 101 11 [1,7,0,5,0,0,3,9,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63764 : Forces 13 101 10 [1,7,0,5,0,0,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step117685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117686⟩, True.intro⟩, step117687⟩, step117688⟩, True.intro⟩, True.intro⟩, step117689⟩, step117690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117691 : Forces 13 101 11 [1,7,0,5,0,0,3,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step117692 : Forces 13 101 11 [1,7,10,5,0,0,3,0,9,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step187669 : Forces 13 101 12 [1,7,0,5,10,0,3,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187670 : Forces 13 101 12 [1,7,11,5,10,0,3,0,9,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step187671 : Forces 13 101 12 [1,7,0,5,10,11,3,0,9,0,2,4] [] Required := by
  refine priced 10002 [(238,p 0xc98a499310712830941442083c518828c2),(238,p 0x64c5249928389418420a2c418820c2),(953,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step275648 : Forces 13 101 13 [1,7,0,5,10,0,3,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step275649 : Forces 13 101 13 [1,7,12,5,10,0,3,11,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275650 : Forces 13 101 13 [1,7,0,5,10,12,3,11,9,0,2,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step275651 : Forces 13 101 13 [1,7,0,5,10,0,3,11,9,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step187672 : Forces 13 101 12 [1,7,0,5,10,0,3,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275649⟩, True.intro⟩, True.intro⟩, step275650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187673 : Forces 13 101 12 [1,7,0,5,10,0,3,0,9,11,2,4] [] Required := by
  refine priced 10001 [(513,p 0x325a0e4c831439882c518828c2),(769,p 0x264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step117693 : Forces 13 101 11 [1,7,0,5,10,0,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step187669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187670⟩, True.intro⟩, True.intro⟩, step187671⟩, True.intro⟩, step187672⟩, True.intro⟩, step187673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187674 : Forces 13 101 12 [1,7,0,5,0,10,3,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step187675 : Forces 13 101 12 [1,7,11,5,0,10,3,0,9,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c420c3c62902946),(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step187676 : Forces 13 101 12 [1,7,0,5,11,10,3,0,9,0,2,4] [] Required := by
  refine priced 10002 [(238,p 0xc98a499310712830941442083c518828c2),(238,p 0x64c5249928389418420a2c418820c2),(953,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step275652 : Forces 13 101 13 [1,7,0,5,0,10,3,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275653 : Forces 13 101 13 [1,7,12,5,0,10,3,11,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275654 : Forces 13 101 13 [1,7,0,5,12,10,3,11,9,0,2,4] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step275655 : Forces 13 101 13 [1,7,0,5,0,10,3,11,9,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step187677 : Forces 13 101 12 [1,7,0,5,0,10,3,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275653⟩, True.intro⟩, step275654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187678 : Forces 13 101 12 [1,7,0,5,0,10,3,0,9,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117694 : Forces 13 101 11 [1,7,0,5,0,10,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step187674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187675⟩, True.intro⟩, step187676⟩, True.intro⟩, True.intro⟩, step187677⟩, True.intro⟩, step187678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187679 : Forces 13 101 12 [1,7,0,5,0,0,3,10,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step187680 : Forces 13 101 12 [1,7,11,5,0,0,3,10,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step275656 : Forces 13 101 13 [1,7,0,5,11,0,3,10,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step275657 : Forces 13 101 13 [1,7,12,5,11,0,3,10,9,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275658 : Forces 13 101 13 [1,7,0,5,11,12,3,10,9,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275659 : Forces 13 101 13 [1,7,0,5,11,0,3,10,9,12,2,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step187681 : Forces 13 101 12 [1,7,0,5,11,0,3,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step275656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275657⟩, True.intro⟩, True.intro⟩, step275658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275660 : Forces 13 101 13 [1,7,0,5,0,11,3,10,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275661 : Forces 13 101 13 [1,7,12,5,0,11,3,10,9,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275662 : Forces 13 101 13 [1,7,0,5,12,11,3,10,9,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275663 : Forces 13 101 13 [1,7,0,5,0,11,3,10,9,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187682 : Forces 13 101 12 [1,7,0,5,0,11,3,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step275660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275661⟩, True.intro⟩, step275662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187683 : Forces 13 101 12 [1,7,0,5,0,0,3,10,9,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117695 : Forces 13 101 11 [1,7,0,5,0,0,3,10,9,0,2,4] [] Required := by
  refine splitGap ?_ step187679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187680⟩, True.intro⟩, step187681⟩, step187682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117696 : Forces 13 101 11 [1,7,0,5,0,0,3,0,9,10,2,4] [] Required := by
  refine priced 10002 [(278,p 0x64c41c9a239482c518828c2),(833,p 0x54941c89e39482c418820c2),(278,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step63765 : Forces 13 101 10 [1,7,0,5,0,0,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step117691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117692⟩, True.intro⟩, step117693⟩, step117694⟩, True.intro⟩, step117695⟩, True.intro⟩, step117696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117697 : Forces 13 101 11 [1,7,0,5,0,0,3,0,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step117698 : Forces 13 101 11 [1,7,10,5,0,0,3,0,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step117699 : Forces 13 101 11 [1,7,0,5,10,0,3,0,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step117700 : Forces 13 101 11 [1,7,0,5,0,10,3,0,0,9,2,4] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e394824418820c2),(1428,p 0x26890838529418c6)] ?_
  decide +kernel

theorem step275664 : Forces 13 101 13 [1,7,0,5,0,0,3,10,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step275665 : Forces 13 101 13 [1,7,12,5,0,0,3,10,0,9,2,4] [] Required := by
  refine priced 10001 [(1667,p 0x5c94a07962948),(3333,p 0x94a47962948)] ?_
  decide +kernel

theorem step275666 : Forces 13 101 13 [1,7,0,5,12,0,3,10,0,9,2,4] [] Required := by
  refine priced 16 [(1,p 0x64c4a05a4e44831439882c518828c2),(2,p 0x12948731820c6),(1,p 0x12948731818c6),(2,p 0x12948631818c6)] ?_
  decide +kernel

theorem step275667 : Forces 13 101 13 [1,7,0,5,0,12,3,10,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step275668 : Forces 13 101 13 [1,7,0,5,0,0,3,10,12,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step187684 : Forces 13 101 12 [1,7,0,5,0,0,3,10,0,9,2,4] [] Required := by
  refine splitGap ?_ step275664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275665⟩, True.intro⟩, step275666⟩, step275667⟩, True.intro⟩, True.intro⟩, step275668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117701 : Forces 13 101 11 [1,7,0,5,0,0,3,10,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187684
  decide +kernel

theorem step117702 : Forces 13 101 11 [1,7,0,5,0,0,3,0,10,9,2,4] [] Required := by
  refine priced 10002 [(278,p 0x64c41c9a239482c518828c2),(833,p 0x54941c89e39482c418820c2),(278,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step63766 : Forces 13 101 10 [1,7,0,5,0,0,3,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step117697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117698⟩, True.intro⟩, step117699⟩, step117700⟩, True.intro⟩, step117701⟩, step117702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30031 : Forces 13 101 9 [1,7,0,5,0,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63761⟩, True.intro⟩, step63762⟩, step63763⟩, True.intro⟩, step63764⟩, step63765⟩, step63766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13820 : Forces 13 101 8 [1,7,0,5,0,0,3,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30031
  decide +kernel

theorem step13821 : Forces 13 101 8 [1,0,7,5,0,0,3,0,0,0,2,4] [] Required := by
  refine priced 10000 [(263,p 0x65964b41c9a241481ca3162882),(263,p 0x6594c941c89e314814a3122082),(790,p 0x6574c941c89e294814a3122082),(263,p 0x32ba64a0e44f14a4122082)] ?_
  decide +kernel

theorem step13822 : Forces 13 101 8 [1,0,0,5,7,0,3,0,0,0,2,4] [] Required := by
  refine priced 17 [(1,p 0x65964b41c89062883106962882),(1,p 0x6594c941c88e62873105922082)] ?_
  decide +kernel

theorem step30032 : Forces 13 101 9 [1,0,0,5,0,7,3,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step30033 : Forces 13 101 9 [1,8,0,5,0,7,3,0,0,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x32ca64a0e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step30034 : Forces 13 101 9 [1,0,8,5,0,7,3,0,0,0,2,4] [] Required := by
  refine priced 10001 [(357,p 0x32cb25a0e25062239481ca3162882),(179,p 0x32ca64a0e21061e314814a3122082),(893,p 0x32ba64a0e21061e294814a3122082),(178,p 0x329a2420e14a50e1882)] ?_
  decide +kernel

theorem step30035 : Forces 13 101 9 [1,0,0,5,8,7,3,0,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step30036 : Forces 13 101 9 [1,0,0,5,0,7,3,8,0,0,2,4] [] Required := by
  refine priced 10002 [(46,p 0x32c98940c49c624c4c929089e3882),(415,p 0x32c98940c49c5a4c4482907962882),(737,p 0x195494a04a4e3c62904922082),(277,p 0xb52838a1082)] ?_
  decide +kernel

theorem step30037 : Forces 13 101 9 [1,0,0,5,0,7,3,0,8,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step30038 : Forces 13 101 9 [1,0,0,5,0,7,3,0,0,8,2,4] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step13823 : Forces 13 101 8 [1,0,0,5,0,7,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step30032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30033⟩, step30034⟩, True.intro⟩, step30035⟩, True.intro⟩, True.intro⟩, step30036⟩, step30037⟩, step30038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30039 : Forces 13 101 9 [1,0,0,5,0,0,3,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step187685 : Forces 13 101 12 [1,8,0,5,0,0,3,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step187686 : Forces 13 101 12 [1,8,11,5,0,0,3,7,0,0,2,4] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e4d120a40e51852882942),(277,p 0x65325281293913452902946),(556,p 0x32992940949c8962948),(278,p 0x6494a47962948)] ?_
  decide +kernel

theorem step187687 : Forces 13 101 12 [1,8,0,5,11,0,3,7,0,0,2,4] [] Required := by
  refine priced 9999 [(385,p 0x1964c4a0624e4c831441883c518828c2),(384,p 0x1964c4a05a4e4c831441883c518828c2),(385,p 0x6494a4398c24318818c2)] ?_
  decide +kernel

theorem step275669 : Forces 13 101 13 [1,8,0,5,0,11,3,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step275670 : Forces 13 101 13 [1,8,12,5,0,11,3,7,0,0,2,4] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step275671 : Forces 13 101 13 [1,8,0,5,12,11,3,7,0,0,2,4] [] Required := by
  refine priced 9998 [(789,p 0x32c98940b49c4a4c3c518828c2),(132,p 0x195494a04a4e2c418820c2),(395,p 0xb52818c6)] ?_
  decide +kernel

theorem step275672 : Forces 13 101 13 [1,8,0,5,0,11,3,7,12,0,2,4] [] Required := by
  refine priced 84 [(1,p 0xc98a48c520628e294622414834518828c2),(5,p 0x64c52462902d4722414834518828c2),(4,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step275673 : Forces 13 101 13 [1,8,0,5,0,11,3,7,0,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187688 : Forces 13 101 12 [1,8,0,5,0,11,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275670⟩, True.intro⟩, step275671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275672⟩, step275673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187689 : Forces 13 101 12 [1,8,0,5,0,0,3,7,11,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c9a2414834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step187690 : Forces 13 101 12 [1,8,0,5,0,0,3,7,0,11,2,4] [] Required := by
  refine priced 10000 [(625,p 0xc98940c49c9a2414834518828c2),(312,p 0x4c94a0796294824318818c2),(626,p 0x12948f2c529020c6),(624,p 0x4a523c529420c6)] ?_
  decide +kernel

theorem step117703 : Forces 13 101 11 [1,8,0,5,0,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step187685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187686⟩, True.intro⟩, step187687⟩, step187688⟩, True.intro⟩, True.intro⟩, step187689⟩, step187690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63767 : Forces 13 101 10 [1,8,0,5,0,0,3,7,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step117703
  decide +kernel

theorem step30040 : Forces 13 101 9 [1,8,0,5,0,0,3,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63767
  decide +kernel

theorem step30041 : Forces 13 101 9 [1,0,8,5,0,0,3,7,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x32c98940c49c9a241481ca3162882),(666,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step30042 : Forces 13 101 9 [1,0,0,5,8,0,3,7,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step30043 : Forces 13 101 9 [1,0,0,5,0,8,3,7,0,0,2,4] [] Required := by
  refine priced 10002 [(46,p 0x32c98940c49c624c4c929089e3882),(415,p 0x32c98940c49c5a4c4482907962882),(737,p 0x195494a04a4e3c62904922082),(277,p 0xb52838a1082)] ?_
  decide +kernel

theorem step30044 : Forces 13 101 9 [1,0,0,5,0,0,3,7,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(834,p 0x631848a1082)] ?_
  decide +kernel

theorem step30045 : Forces 13 101 9 [1,0,0,5,0,0,3,7,0,8,2,4] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step13824 : Forces 13 101 8 [1,0,0,5,0,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step30039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30040⟩, step30041⟩, True.intro⟩, step30042⟩, step30043⟩, True.intro⟩, True.intro⟩, step30044⟩, step30045⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
