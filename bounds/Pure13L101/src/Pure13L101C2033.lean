import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97144 : Forces 13 101 10 [4,1,0,3,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97145 : Forces 13 101 10 [4,1,9,3,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step97146 : Forces 13 101 10 [4,1,0,3,9,7,0,0,0,0,6,2] [] Required := by
  refine priced 10005 [(435,p 0x32cb2990730839439c834618830c2),(435,p 0x32caa990730839439c834618828c2),(3043,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step162860 : Forces 13 101 11 [4,1,0,3,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162861 : Forces 13 101 11 [4,1,10,3,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step162862 : Forces 13 101 11 [4,1,0,3,10,7,9,0,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step249364 : Forces 13 101 12 [4,1,0,3,0,7,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249365 : Forces 13 101 12 [4,1,11,3,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step249366 : Forces 13 101 12 [4,1,0,3,11,7,9,10,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step346486 : Forces 13 101 13 [4,1,0,3,0,7,9,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346487 : Forces 13 101 13 [4,1,12,3,0,7,9,10,11,0,6,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step346488 : Forces 13 101 13 [4,1,0,3,12,7,9,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step402668 : Forces 13 101 14 [4,1,0,3,0,7,9,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step402669 : Forces 13 101 14 [4,1,13,3,0,7,9,10,11,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step402670 : Forces 13 101 14 [4,1,0,3,13,7,9,10,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346489 : Forces 13 101 13 [4,1,0,3,0,7,9,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step402668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402669⟩, True.intro⟩, step402670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249367 : Forces 13 101 12 [4,1,0,3,0,7,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step346486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346487⟩, True.intro⟩, step346488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249368 : Forces 13 101 12 [4,1,0,3,0,7,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step162863 : Forces 13 101 11 [4,1,0,3,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step249364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249365⟩, True.intro⟩, step249366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249367⟩, step249368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249369 : Forces 13 101 12 [4,1,0,3,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step249370 : Forces 13 101 12 [4,1,11,3,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step249371 : Forces 13 101 12 [4,1,0,3,11,7,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0xc98a4992907128308414420834618828c2),(869,p 0x3262924c941c420c24418820c2),(435,p 0xa5284210)] ?_
  decide +kernel

theorem step346490 : Forces 13 101 13 [4,1,0,3,0,7,9,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346491 : Forces 13 101 13 [4,1,12,3,0,7,9,11,10,0,6,2] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step346492 : Forces 13 101 13 [4,1,0,3,12,7,9,11,10,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step346493 : Forces 13 101 13 [4,1,0,3,0,7,9,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step249372 : Forces 13 101 12 [4,1,0,3,0,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step346490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346491⟩, True.intro⟩, step346492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249373 : Forces 13 101 12 [4,1,0,3,0,7,9,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step162864 : Forces 13 101 11 [4,1,0,3,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step249369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249370⟩, True.intro⟩, step249371⟩, True.intro⟩, True.intro⟩, step249372⟩, True.intro⟩, step249373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162865 : Forces 13 101 11 [4,1,0,3,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step97147 : Forces 13 101 10 [4,1,0,3,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step162860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162861⟩, True.intro⟩, step162862⟩, True.intro⟩, True.intro⟩, step162863⟩, step162864⟩, step162865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162866 : Forces 13 101 11 [4,1,0,3,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162867 : Forces 13 101 11 [4,1,10,3,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step162868 : Forces 13 101 11 [4,1,0,3,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step249374 : Forces 13 101 12 [4,1,0,3,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249375 : Forces 13 101 12 [4,1,11,3,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step249376 : Forces 13 101 12 [4,1,0,3,11,7,10,9,0,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x32c98940949c4a4c34618830c2),(667,p 0x32c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step346494 : Forces 13 101 13 [4,1,0,3,0,7,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346495 : Forces 13 101 13 [4,1,12,3,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step346496 : Forces 13 101 13 [4,1,0,3,12,7,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step346497 : Forces 13 101 13 [4,1,0,3,0,7,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249377 : Forces 13 101 12 [4,1,0,3,0,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step346494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346495⟩, True.intro⟩, step346496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249378 : Forces 13 101 12 [4,1,0,3,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step162869 : Forces 13 101 11 [4,1,0,3,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step249374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249375⟩, True.intro⟩, step249376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249377⟩, step249378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249379 : Forces 13 101 12 [4,1,0,3,0,7,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249380 : Forces 13 101 12 [4,1,11,3,0,7,0,9,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step249381 : Forces 13 101 12 [4,1,0,3,11,7,0,9,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step346498 : Forces 13 101 13 [4,1,0,3,0,7,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346499 : Forces 13 101 13 [4,1,12,3,0,7,11,9,10,0,6,2] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step346500 : Forces 13 101 13 [4,1,0,3,12,7,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step346501 : Forces 13 101 13 [4,1,0,3,0,7,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step249382 : Forces 13 101 12 [4,1,0,3,0,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step346498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346499⟩, True.intro⟩, step346500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249383 : Forces 13 101 12 [4,1,0,3,0,7,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162870 : Forces 13 101 11 [4,1,0,3,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step249379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249380⟩, True.intro⟩, step249381⟩, True.intro⟩, step249382⟩, True.intro⟩, True.intro⟩, step249383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249384 : Forces 13 101 12 [4,1,0,3,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249385 : Forces 13 101 12 [4,1,11,3,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step249386 : Forces 13 101 12 [4,1,0,3,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step249387 : Forces 13 101 12 [4,1,0,3,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step346502 : Forces 13 101 13 [4,1,0,3,0,7,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step346503 : Forces 13 101 13 [4,1,12,3,0,7,0,9,11,10,6,2] [] Required := by
  refine collision 1 4 9 11 16 ?_
  decide +kernel

theorem step346504 : Forces 13 101 13 [4,1,0,3,12,7,0,9,11,10,6,2] [] Required := by
  refine priced 11 [(1,p 0xa92730839441c834618828c2)] ?_
  decide +kernel

theorem step346505 : Forces 13 101 13 [4,1,0,3,0,7,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step249388 : Forces 13 101 12 [4,1,0,3,0,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step346502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346503⟩, True.intro⟩, step346504⟩, True.intro⟩, step346505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162871 : Forces 13 101 11 [4,1,0,3,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step249384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249385⟩, True.intro⟩, step249386⟩, True.intro⟩, step249387⟩, True.intro⟩, step249388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97148 : Forces 13 101 10 [4,1,0,3,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step162866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162867⟩, True.intro⟩, step162868⟩, True.intro⟩, step162869⟩, True.intro⟩, step162870⟩, step162871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162872 : Forces 13 101 11 [4,1,0,3,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162873 : Forces 13 101 11 [4,1,10,3,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step162874 : Forces 13 101 11 [4,1,0,3,10,7,0,0,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314932992730839439c834618828c2),(1,p 0x1931492a990730739439c82c518828c2),(4,p 0x294a2239ce)] ?_
  decide +kernel

theorem step249389 : Forces 13 101 12 [4,1,0,3,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step249390 : Forces 13 101 12 [4,1,11,3,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step249391 : Forces 13 101 12 [4,1,0,3,11,7,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0xc98a4992907128308414420834618828c2),(869,p 0x3262924c941c420c24418820c2),(435,p 0xa5284210)] ?_
  decide +kernel

theorem step346506 : Forces 13 101 13 [4,1,0,3,0,7,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346507 : Forces 13 101 13 [4,1,12,3,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step346508 : Forces 13 101 13 [4,1,0,3,12,7,10,11,9,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e34618828c2),(527,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step346509 : Forces 13 101 13 [4,1,0,3,0,7,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249392 : Forces 13 101 12 [4,1,0,3,0,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step346506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346507⟩, True.intro⟩, step346508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249393 : Forces 13 101 12 [4,1,0,3,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step162875 : Forces 13 101 11 [4,1,0,3,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249390⟩, True.intro⟩, step249391⟩, True.intro⟩, True.intro⟩, step249392⟩, True.intro⟩, step249393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249394 : Forces 13 101 12 [4,1,0,3,0,7,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249395 : Forces 13 101 12 [4,1,11,3,0,7,0,10,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step249396 : Forces 13 101 12 [4,1,0,3,11,7,0,10,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step346510 : Forces 13 101 13 [4,1,0,3,0,7,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346511 : Forces 13 101 13 [4,1,12,3,0,7,11,10,9,0,6,2] [] Required := by
  refine priced 10001 [(833,p 0x19314914a40f18a40a51852882942),(834,p 0x192d491a3148)] ?_
  decide +kernel

theorem step346512 : Forces 13 101 13 [4,1,0,3,12,7,11,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step346513 : Forces 13 101 13 [4,1,0,3,0,7,11,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step249397 : Forces 13 101 12 [4,1,0,3,0,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step346510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346511⟩, True.intro⟩, step346512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249398 : Forces 13 101 12 [4,1,0,3,0,7,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162876 : Forces 13 101 11 [4,1,0,3,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step249394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249395⟩, True.intro⟩, step249396⟩, True.intro⟩, step249397⟩, True.intro⟩, True.intro⟩, step249398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162877 : Forces 13 101 11 [4,1,0,3,0,7,0,0,9,10,6,2] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step97149 : Forces 13 101 10 [4,1,0,3,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step162872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162873⟩, True.intro⟩, step162874⟩, True.intro⟩, step162875⟩, step162876⟩, True.intro⟩, step162877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162878 : Forces 13 101 11 [4,1,0,3,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162879 : Forces 13 101 11 [4,1,10,3,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162880 : Forces 13 101 11 [4,1,0,3,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step162881 : Forces 13 101 11 [4,1,0,3,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step249399 : Forces 13 101 12 [4,1,0,3,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249400 : Forces 13 101 12 [4,1,11,3,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249401 : Forces 13 101 12 [4,1,0,3,11,7,0,10,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step346514 : Forces 13 101 13 [4,1,0,3,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346515 : Forces 13 101 13 [4,1,12,3,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346516 : Forces 13 101 13 [4,1,0,3,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step346517 : Forces 13 101 13 [4,1,0,3,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step249402 : Forces 13 101 12 [4,1,0,3,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step346514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346515⟩, True.intro⟩, step346516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346518 : Forces 13 101 13 [4,1,0,3,0,7,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step346519 : Forces 13 101 13 [4,1,12,3,0,7,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346520 : Forces 13 101 13 [4,1,0,3,12,7,0,10,11,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step402671 : Forces 13 101 14 [4,1,0,3,0,7,12,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step402672 : Forces 13 101 14 [4,1,13,3,0,7,12,10,11,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step402673 : Forces 13 101 14 [4,1,0,3,13,7,12,10,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step346521 : Forces 13 101 13 [4,1,0,3,0,7,12,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step402671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402672⟩, True.intro⟩, step402673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249403 : Forces 13 101 12 [4,1,0,3,0,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step346518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346519⟩, True.intro⟩, step346520⟩, True.intro⟩, step346521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162882 : Forces 13 101 11 [4,1,0,3,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step249399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249400⟩, True.intro⟩, step249401⟩, True.intro⟩, step249402⟩, True.intro⟩, step249403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162883 : Forces 13 101 11 [4,1,0,3,0,7,0,0,10,9,6,2] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step97150 : Forces 13 101 10 [4,1,0,3,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step162878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162879⟩, True.intro⟩, step162880⟩, True.intro⟩, step162881⟩, step162882⟩, step162883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47295 : Forces 13 101 9 [4,1,0,3,0,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97145⟩, True.intro⟩, step97146⟩, True.intro⟩, step97147⟩, step97148⟩, step97149⟩, step97150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20596 : Forces 13 101 8 [4,1,0,3,0,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47295
  decide +kernel

theorem step97151 : Forces 13 101 10 [4,1,0,3,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97152 : Forces 13 101 10 [4,1,9,3,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step97153 : Forces 13 101 10 [4,1,0,3,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x32caa4a0e44731439882c518820c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step162884 : Forces 13 101 11 [4,1,0,3,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162885 : Forces 13 101 11 [4,1,10,3,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step162886 : Forces 13 101 11 [4,1,0,3,10,9,7,0,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step249404 : Forces 13 101 12 [4,1,0,3,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249405 : Forces 13 101 12 [4,1,11,3,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step249406 : Forces 13 101 12 [4,1,0,3,11,9,7,10,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step346522 : Forces 13 101 13 [4,1,0,3,0,9,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346523 : Forces 13 101 13 [4,1,12,3,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step346524 : Forces 13 101 13 [4,1,0,3,12,9,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step402674 : Forces 13 101 14 [4,1,0,3,0,9,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step402675 : Forces 13 101 14 [4,1,13,3,0,9,7,10,11,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step402676 : Forces 13 101 14 [4,1,0,3,13,9,7,10,11,12,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step346525 : Forces 13 101 13 [4,1,0,3,0,9,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step402674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402675⟩, True.intro⟩, step402676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249407 : Forces 13 101 12 [4,1,0,3,0,9,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step346522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346523⟩, True.intro⟩, step346524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249408 : Forces 13 101 12 [4,1,0,3,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step162887 : Forces 13 101 11 [4,1,0,3,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step249404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249405⟩, True.intro⟩, step249406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249407⟩, step249408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249409 : Forces 13 101 12 [4,1,0,3,0,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step249410 : Forces 13 101 12 [4,1,11,3,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step249411 : Forces 13 101 12 [4,1,0,3,11,9,7,0,10,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0xc98a4992907128308414420834618828c2),(869,p 0x3262924c941c420c24418820c2),(435,p 0xa5284210)] ?_
  decide +kernel

theorem step346526 : Forces 13 101 13 [4,1,0,3,0,9,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346527 : Forces 13 101 13 [4,1,12,3,0,9,7,11,10,0,6,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step346528 : Forces 13 101 13 [4,1,0,3,12,9,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step346529 : Forces 13 101 13 [4,1,0,3,0,9,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step249412 : Forces 13 101 12 [4,1,0,3,0,9,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step346526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346527⟩, True.intro⟩, step346528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249413 : Forces 13 101 12 [4,1,0,3,0,9,7,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step162888 : Forces 13 101 11 [4,1,0,3,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step249409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249410⟩, True.intro⟩, step249411⟩, True.intro⟩, True.intro⟩, step249412⟩, True.intro⟩, step249413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162889 : Forces 13 101 11 [4,1,0,3,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step97154 : Forces 13 101 10 [4,1,0,3,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step162884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162885⟩, True.intro⟩, step162886⟩, True.intro⟩, True.intro⟩, step162887⟩, step162888⟩, step162889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162890 : Forces 13 101 11 [4,1,0,3,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162891 : Forces 13 101 11 [4,1,10,3,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step162892 : Forces 13 101 11 [4,1,0,3,10,0,7,9,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step249414 : Forces 13 101 12 [4,1,0,3,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249415 : Forces 13 101 12 [4,1,11,3,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249416 : Forces 13 101 12 [4,1,0,3,11,10,7,9,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step346530 : Forces 13 101 13 [4,1,0,3,0,10,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346531 : Forces 13 101 13 [4,1,12,3,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step346532 : Forces 13 101 13 [4,1,0,3,12,10,7,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step346533 : Forces 13 101 13 [4,1,0,3,0,10,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249417 : Forces 13 101 12 [4,1,0,3,0,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step346530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346531⟩, True.intro⟩, step346532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249418 : Forces 13 101 12 [4,1,0,3,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step162893 : Forces 13 101 11 [4,1,0,3,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step249414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249415⟩, True.intro⟩, step249416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249417⟩, step249418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249419 : Forces 13 101 12 [4,1,0,3,0,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step249420 : Forces 13 101 12 [4,1,11,3,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step249421 : Forces 13 101 12 [4,1,0,3,11,0,7,9,10,0,6,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step346534 : Forces 13 101 13 [4,1,0,3,0,11,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346535 : Forces 13 101 13 [4,1,12,3,0,11,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step346536 : Forces 13 101 13 [4,1,0,3,12,11,7,9,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step346537 : Forces 13 101 13 [4,1,0,3,0,11,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step249422 : Forces 13 101 12 [4,1,0,3,0,11,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step346534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346535⟩, True.intro⟩, step346536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249423 : Forces 13 101 12 [4,1,0,3,0,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162894 : Forces 13 101 11 [4,1,0,3,0,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step249419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249420⟩, True.intro⟩, step249421⟩, step249422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162895 : Forces 13 101 11 [4,1,0,3,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step97155 : Forces 13 101 10 [4,1,0,3,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step162890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162891⟩, True.intro⟩, step162892⟩, step162893⟩, True.intro⟩, True.intro⟩, step162894⟩, step162895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162896 : Forces 13 101 11 [4,1,0,3,0,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162897 : Forces 13 101 11 [4,1,10,3,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step162898 : Forces 13 101 11 [4,1,0,3,10,0,7,0,9,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step249424 : Forces 13 101 12 [4,1,0,3,0,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step249425 : Forces 13 101 12 [4,1,11,3,0,10,7,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step249426 : Forces 13 101 12 [4,1,0,3,11,10,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a499290712830841442082c518828c2),(625,p 0x32629254941c420c2c518820c2),(208,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step346538 : Forces 13 101 13 [4,1,0,3,0,10,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346539 : Forces 13 101 13 [4,1,12,3,0,10,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step346540 : Forces 13 101 13 [4,1,0,3,12,10,7,11,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step346541 : Forces 13 101 13 [4,1,0,3,0,10,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249427 : Forces 13 101 12 [4,1,0,3,0,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step346538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346539⟩, True.intro⟩, step346540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249428 : Forces 13 101 12 [4,1,0,3,0,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step162899 : Forces 13 101 11 [4,1,0,3,0,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249425⟩, True.intro⟩, step249426⟩, True.intro⟩, True.intro⟩, step249427⟩, True.intro⟩, step249428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249429 : Forces 13 101 12 [4,1,0,3,0,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step249430 : Forces 13 101 12 [4,1,11,3,0,0,7,10,9,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step249431 : Forces 13 101 12 [4,1,0,3,11,0,7,10,9,0,6,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step346542 : Forces 13 101 13 [4,1,0,3,0,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346543 : Forces 13 101 13 [4,1,12,3,0,11,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step346544 : Forces 13 101 13 [4,1,0,3,12,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step346545 : Forces 13 101 13 [4,1,0,3,0,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step249432 : Forces 13 101 12 [4,1,0,3,0,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step346542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346543⟩, True.intro⟩, step346544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249433 : Forces 13 101 12 [4,1,0,3,0,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162900 : Forces 13 101 11 [4,1,0,3,0,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step249429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249430⟩, True.intro⟩, step249431⟩, step249432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162901 : Forces 13 101 11 [4,1,0,3,0,0,7,0,9,10,6,2] [] Required := by
  refine priced 10001 [(769,p 0x64a41c99e39482c518828c2),(385,p 0x54941c89e39482c518820c2)] ?_
  decide +kernel

theorem step97156 : Forces 13 101 10 [4,1,0,3,0,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step162896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162897⟩, True.intro⟩, step162898⟩, step162899⟩, True.intro⟩, step162900⟩, True.intro⟩, step162901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162902 : Forces 13 101 11 [4,1,0,3,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162903 : Forces 13 101 11 [4,1,10,3,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162904 : Forces 13 101 11 [4,1,0,3,10,0,7,0,0,9,6,2] [] Required := by
  refine priced 25 [(1,p 0xcb2520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step162905 : Forces 13 101 11 [4,1,0,3,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step162906 : Forces 13 101 11 [4,1,0,3,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162907 : Forces 13 101 11 [4,1,0,3,0,0,7,0,10,9,6,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step97157 : Forces 13 101 10 [4,1,0,3,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step162902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162903⟩, True.intro⟩, step162904⟩, step162905⟩, True.intro⟩, step162906⟩, step162907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47296 : Forces 13 101 9 [4,1,0,3,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97152⟩, True.intro⟩, step97153⟩, step97154⟩, True.intro⟩, step97155⟩, step97156⟩, step97157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20597 : Forces 13 101 8 [4,1,0,3,0,0,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47296
  decide +kernel

end Pure13L101
