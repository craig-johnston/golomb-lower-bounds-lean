import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32588 : Forces 13 101 9 [1,3,0,7,0,6,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step32589 : Forces 13 101 9 [1,3,8,7,0,6,5,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step32590 : Forces 13 101 9 [1,3,0,7,8,6,5,0,0,0,0,2] [] Required := by
  refine priced 9998 [(476,p 0x659659290714830941442083c718838c2),(476,p 0x196594c941c420c24418820c2),(953,p 0x32aa64210),(714,p 0x325294)] ?_
  decide +kernel

theorem step69705 : Forces 13 101 10 [1,3,0,7,0,6,5,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step69706 : Forces 13 101 10 [1,3,9,7,0,6,5,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step69707 : Forces 13 101 10 [1,3,0,7,9,6,5,8,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69708 : Forces 13 101 10 [1,3,0,7,0,6,5,8,9,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step126968 : Forces 13 101 11 [1,3,0,7,0,6,5,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126969 : Forces 13 101 11 [1,3,10,7,0,6,5,8,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126970 : Forces 13 101 11 [1,3,0,7,10,6,5,8,0,9,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step126971 : Forces 13 101 11 [1,3,0,7,0,6,5,8,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step126972 : Forces 13 101 11 [1,3,0,7,0,6,5,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step69709 : Forces 13 101 10 [1,3,0,7,0,6,5,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step126968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126969⟩, True.intro⟩, step126970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126971⟩, True.intro⟩, step126972⟩, True.intro⟩
  decide +kernel

theorem step69710 : Forces 13 101 10 [1,3,0,7,0,6,5,8,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32591 : Forces 13 101 9 [1,3,0,7,0,6,5,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step69705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69706⟩, True.intro⟩, step69707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69708⟩, step69709⟩, step69710⟩, True.intro⟩
  decide +kernel

theorem step69711 : Forces 13 101 10 [1,3,0,7,0,6,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step69712 : Forces 13 101 10 [1,3,9,7,0,6,5,0,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6593149264a0e21061e3148),(1,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step69713 : Forces 13 101 10 [1,3,0,7,9,6,5,0,8,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step69714 : Forces 13 101 10 [1,3,0,7,0,6,5,9,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step69715 : Forces 13 101 10 [1,3,0,7,0,6,5,0,8,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a4a0e25061e394824418820c2),(834,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69716 : Forces 13 101 10 [1,3,0,7,0,6,5,0,8,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32592 : Forces 13 101 9 [1,3,0,7,0,6,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step69711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69712⟩, True.intro⟩, step69713⟩, True.intro⟩, True.intro⟩, step69714⟩, True.intro⟩, step69715⟩, step69716⟩, True.intro⟩
  decide +kernel

theorem step69717 : Forces 13 101 10 [1,3,0,7,0,6,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69718 : Forces 13 101 10 [1,3,9,7,0,6,5,0,0,8,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step126973 : Forces 13 101 11 [1,3,0,7,9,6,5,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126974 : Forces 13 101 11 [1,3,10,7,9,6,5,0,0,8,0,2] [] Required := by
  refine collision 1 4 4 7 20 ?_
  decide +kernel

theorem step126975 : Forces 13 101 11 [1,3,0,7,9,6,5,10,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step126976 : Forces 13 101 11 [1,3,0,7,9,6,5,0,10,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step126977 : Forces 13 101 11 [1,3,0,7,9,6,5,0,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step69719 : Forces 13 101 10 [1,3,0,7,9,6,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step126973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126975⟩, step126976⟩, True.intro⟩, step126977⟩, True.intro⟩
  decide +kernel

theorem step126978 : Forces 13 101 11 [1,3,0,7,0,6,5,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126979 : Forces 13 101 11 [1,3,10,7,0,6,5,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step126980 : Forces 13 101 11 [1,3,0,7,10,6,5,9,0,8,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step126981 : Forces 13 101 11 [1,3,0,7,0,6,5,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step126982 : Forces 13 101 11 [1,3,0,7,0,6,5,9,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step69720 : Forces 13 101 10 [1,3,0,7,0,6,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step126978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126979⟩, True.intro⟩, step126980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126981⟩, True.intro⟩, step126982⟩, True.intro⟩
  decide +kernel

theorem step69721 : Forces 13 101 10 [1,3,0,7,0,6,5,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69722 : Forces 13 101 10 [1,3,0,7,0,6,5,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32593 : Forces 13 101 9 [1,3,0,7,0,6,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step69717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69718⟩, True.intro⟩, step69719⟩, True.intro⟩, True.intro⟩, step69720⟩, step69721⟩, True.intro⟩, step69722⟩, True.intro⟩
  decide +kernel

theorem step69723 : Forces 13 101 10 [1,3,0,7,0,6,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69724 : Forces 13 101 10 [1,3,9,7,0,6,5,0,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step291604 : Forces 13 101 13 [1,3,0,7,9,6,5,0,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step291605 : Forces 13 101 13 [1,3,12,7,9,6,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step291606 : Forces 13 101 13 [1,3,0,7,9,6,5,12,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x195494a04a4e24418820c2),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step370367 : Forces 13 101 14 [1,3,0,7,9,6,5,0,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370368 : Forces 13 101 14 [1,3,13,7,9,6,5,0,12,0,8,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step370369 : Forces 13 101 14 [1,3,0,7,9,6,5,13,12,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step414808 : Forces 13 101 15 [1,3,0,7,9,6,5,0,12,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414809 : Forces 13 101 15 [1,3,14,7,9,6,5,0,12,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step414810 : Forces 13 101 15 [1,3,0,7,9,6,5,14,12,13,8,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step370370 : Forces 13 101 14 [1,3,0,7,9,6,5,0,12,13,8,2] [] Required := by
  refine splitGap ?_ step414808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291607 : Forces 13 101 13 [1,3,0,7,9,6,5,0,12,0,8,2] [] Required := by
  refine splitGap ?_ step370367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370369⟩, True.intro⟩, step370370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291608 : Forces 13 101 13 [1,3,0,7,9,6,5,0,0,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step201269 : Forces 13 101 12 [1,3,0,7,9,6,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step291604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291606⟩, step291607⟩, step291608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126983 : Forces 13 101 11 [1,3,0,7,9,6,5,0,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201269
  decide +kernel

theorem step69725 : Forces 13 101 10 [1,3,0,7,9,6,5,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126983
  decide +kernel

theorem step291609 : Forces 13 101 13 [1,3,0,7,0,6,5,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step291610 : Forces 13 101 13 [1,3,12,7,0,6,5,9,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step370371 : Forces 13 101 14 [1,3,0,7,12,6,5,9,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step370372 : Forces 13 101 14 [1,3,13,7,12,6,5,9,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step370373 : Forces 13 101 14 [1,3,0,7,12,6,5,9,13,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x32529224418820c2),(3333,p 0x5294)] ?_
  decide +kernel

theorem step370374 : Forces 13 101 14 [1,3,0,7,12,6,5,9,0,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step291611 : Forces 13 101 13 [1,3,0,7,12,6,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step370371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370373⟩, step370374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370375 : Forces 13 101 14 [1,3,0,7,0,6,5,9,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370376 : Forces 13 101 14 [1,3,13,7,0,6,5,9,12,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step370377 : Forces 13 101 14 [1,3,0,7,13,6,5,9,12,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step370378 : Forces 13 101 14 [1,3,0,7,0,6,5,9,12,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step291612 : Forces 13 101 13 [1,3,0,7,0,6,5,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step370375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370376⟩, True.intro⟩, step370377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291613 : Forces 13 101 13 [1,3,0,7,0,6,5,9,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step201270 : Forces 13 101 12 [1,3,0,7,0,6,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step291609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291610⟩, True.intro⟩, step291611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291612⟩, step291613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126984 : Forces 13 101 11 [1,3,0,7,0,6,5,9,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201270
  decide +kernel

theorem step69726 : Forces 13 101 10 [1,3,0,7,0,6,5,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126984
  decide +kernel

theorem step291614 : Forces 13 101 13 [1,3,0,7,0,6,5,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step370379 : Forces 13 101 14 [1,3,12,7,0,6,5,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step370380 : Forces 13 101 14 [1,3,12,7,13,6,5,0,9,0,8,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step370381 : Forces 13 101 14 [1,3,12,7,0,6,5,13,9,0,8,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step370382 : Forces 13 101 14 [1,3,12,7,0,6,5,0,9,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step291615 : Forces 13 101 13 [1,3,12,7,0,6,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step370379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370380⟩, True.intro⟩, True.intro⟩, step370381⟩, True.intro⟩, step370382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370383 : Forces 13 101 14 [1,3,0,7,12,6,5,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370384 : Forces 13 101 14 [1,3,13,7,12,6,5,0,9,0,8,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step370385 : Forces 13 101 14 [1,3,0,7,12,6,5,13,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370386 : Forces 13 101 14 [1,3,0,7,12,6,5,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step291616 : Forces 13 101 13 [1,3,0,7,12,6,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step370383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370385⟩, True.intro⟩, step370386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370387 : Forces 13 101 14 [1,3,0,7,0,6,5,12,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370388 : Forces 13 101 14 [1,3,13,7,0,6,5,12,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370389 : Forces 13 101 14 [1,3,0,7,13,6,5,12,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step370390 : Forces 13 101 14 [1,3,0,7,0,6,5,12,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step291617 : Forces 13 101 13 [1,3,0,7,0,6,5,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step370387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370388⟩, True.intro⟩, step370389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370391 : Forces 13 101 14 [1,3,0,7,0,6,5,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370392 : Forces 13 101 14 [1,3,13,7,0,6,5,0,9,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step370393 : Forces 13 101 14 [1,3,0,7,13,6,5,0,9,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step370394 : Forces 13 101 14 [1,3,0,7,0,6,5,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291618 : Forces 13 101 13 [1,3,0,7,0,6,5,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step370391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370392⟩, True.intro⟩, step370393⟩, True.intro⟩, True.intro⟩, step370394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201271 : Forces 13 101 12 [1,3,0,7,0,6,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step291614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291615⟩, True.intro⟩, step291616⟩, True.intro⟩, True.intro⟩, step291617⟩, True.intro⟩, step291618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126985 : Forces 13 101 11 [1,3,0,7,0,6,5,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201271
  decide +kernel

theorem step69727 : Forces 13 101 10 [1,3,0,7,0,6,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126985
  decide +kernel

theorem step291619 : Forces 13 101 13 [1,3,0,7,0,6,5,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step291620 : Forces 13 101 13 [1,3,12,7,0,6,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291621 : Forces 13 101 13 [1,3,0,7,12,6,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step291622 : Forces 13 101 13 [1,3,0,7,0,6,5,12,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step370395 : Forces 13 101 14 [1,3,0,7,0,6,5,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370396 : Forces 13 101 14 [1,3,13,7,0,6,5,0,12,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370397 : Forces 13 101 14 [1,3,0,7,13,6,5,0,12,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414811 : Forces 13 101 15 [1,3,0,7,0,6,5,13,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414812 : Forces 13 101 15 [1,3,14,7,0,6,5,13,12,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414813 : Forces 13 101 15 [1,3,0,7,14,6,5,13,12,9,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step370398 : Forces 13 101 14 [1,3,0,7,0,6,5,13,12,9,8,2] [] Required := by
  refine splitGap ?_ step414811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414812⟩, True.intro⟩, step414813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291623 : Forces 13 101 13 [1,3,0,7,0,6,5,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step370395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370396⟩, True.intro⟩, step370397⟩, True.intro⟩, True.intro⟩, step370398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201272 : Forces 13 101 12 [1,3,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step291619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291620⟩, True.intro⟩, step291621⟩, True.intro⟩, True.intro⟩, step291622⟩, step291623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126986 : Forces 13 101 11 [1,3,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step201272
  decide +kernel

theorem step69728 : Forces 13 101 10 [1,3,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126986
  decide +kernel

theorem step32594 : Forces 13 101 9 [1,3,0,7,0,6,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step69723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69724⟩, True.intro⟩, step69725⟩, True.intro⟩, True.intro⟩, step69726⟩, step69727⟩, step69728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14533 : Forces 13 101 8 [1,3,0,7,0,6,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32589⟩, True.intro⟩, step32590⟩, True.intro⟩, True.intro⟩, step32591⟩, step32592⟩, step32593⟩, step32594⟩, True.intro⟩
  decide +kernel

theorem step32595 : Forces 13 101 9 [1,3,0,0,7,6,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step32596 : Forces 13 101 9 [1,3,8,0,7,6,5,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step32597 : Forces 13 101 9 [1,3,0,8,7,6,5,0,0,0,0,2] [] Required := by
  refine priced 9998 [(476,p 0x659659290714830941442083c718838c2),(476,p 0x196594c941c420c24418820c2),(953,p 0x32aa64210),(714,p 0x325294)] ?_
  decide +kernel

theorem step32598 : Forces 13 101 9 [1,3,0,0,7,6,5,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step69729 : Forces 13 101 10 [1,3,0,0,7,6,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step69730 : Forces 13 101 10 [1,3,9,0,7,6,5,0,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step69731 : Forces 13 101 10 [1,3,0,9,7,6,5,0,8,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step69732 : Forces 13 101 10 [1,3,0,0,7,6,5,9,8,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step126987 : Forces 13 101 11 [1,3,0,0,7,6,5,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126988 : Forces 13 101 11 [1,3,10,0,7,6,5,0,8,9,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126989 : Forces 13 101 11 [1,3,0,10,7,6,5,0,8,9,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step126990 : Forces 13 101 11 [1,3,0,0,7,6,5,10,8,9,0,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step414814 : Forces 13 101 15 [1,3,0,0,7,6,5,0,8,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step414815 : Forces 13 101 15 [1,3,14,0,7,6,5,0,8,9,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step414816 : Forces 13 101 15 [1,3,0,14,7,6,5,0,8,9,10,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step414817 : Forces 13 101 15 [1,3,0,0,7,6,5,14,8,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step370399 : Forces 13 101 14 [1,3,0,0,7,6,5,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step414814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414815⟩, step414816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291624 : Forces 13 101 13 [1,3,0,0,7,6,5,0,8,9,10,2] [] Required := by
  refine advance 4 6 ?_ step370399
  decide +kernel

theorem step201273 : Forces 13 101 12 [1,3,0,0,7,6,5,0,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step291624
  decide +kernel

theorem step126991 : Forces 13 101 11 [1,3,0,0,7,6,5,0,8,9,10,2] [] Required := by
  refine advance 5 7 ?_ step201273
  decide +kernel

theorem step69733 : Forces 13 101 10 [1,3,0,0,7,6,5,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step126987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126988⟩, step126989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126990⟩, True.intro⟩, True.intro⟩, step126991⟩, True.intro⟩
  decide +kernel

theorem step69734 : Forces 13 101 10 [1,3,0,0,7,6,5,0,8,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32599 : Forces 13 101 9 [1,3,0,0,7,6,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step69729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69730⟩, step69731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69732⟩, True.intro⟩, step69733⟩, step69734⟩, True.intro⟩
  decide +kernel

theorem step69735 : Forces 13 101 10 [1,3,0,0,7,6,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step69736 : Forces 13 101 10 [1,3,9,0,7,6,5,0,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step69737 : Forces 13 101 10 [1,3,0,9,7,6,5,0,0,8,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d4659310714830a4144a083c718838c2),(1250,p 0x64c5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step69738 : Forces 13 101 10 [1,3,0,0,7,6,5,9,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0624e292614929344718838c2),(588,p 0xc98b515252812938d1c318818c2),(294,p 0x64c5a8a92940d1c318818c2),(883,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step126992 : Forces 13 101 11 [1,3,0,0,7,6,5,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126993 : Forces 13 101 11 [1,3,10,0,7,6,5,0,9,8,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126994 : Forces 13 101 11 [1,3,0,10,7,6,5,0,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step126995 : Forces 13 101 11 [1,3,0,0,7,6,5,10,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126996 : Forces 13 101 11 [1,3,0,0,7,6,5,0,9,8,10,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step69739 : Forces 13 101 10 [1,3,0,0,7,6,5,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step126992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126993⟩, step126994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126995⟩, True.intro⟩, True.intro⟩, step126996⟩, True.intro⟩
  decide +kernel

theorem step69740 : Forces 13 101 10 [1,3,0,0,7,6,5,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32600 : Forces 13 101 9 [1,3,0,0,7,6,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step69735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69736⟩, step69737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69738⟩, step69739⟩, True.intro⟩, step69740⟩, True.intro⟩
  decide +kernel

theorem step69741 : Forces 13 101 10 [1,3,0,0,7,6,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step69742 : Forces 13 101 10 [1,3,9,0,7,6,5,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step69743 : Forces 13 101 10 [1,3,0,9,7,6,5,0,0,0,8,2] [] Required := by
  refine priced 9997 [(370,p 0x19659290714830941442083c718838c2),(741,p 0x6554c841c420c24418820c2),(1852,p 0xaa64210),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step69744 : Forces 13 101 10 [1,3,0,0,7,6,5,9,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step291625 : Forces 13 101 13 [1,3,0,0,7,6,5,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step291626 : Forces 13 101 13 [1,3,12,0,7,6,5,0,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step414818 : Forces 13 101 15 [1,3,0,12,7,6,5,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414819 : Forces 13 101 15 [1,3,14,12,7,6,5,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414820 : Forces 13 101 15 [1,3,0,12,7,6,5,14,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step436663 : Forces 13 101 16 [1,3,0,12,7,6,5,0,9,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436664 : Forces 13 101 16 [1,3,15,12,7,6,5,0,9,14,8,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step436665 : Forces 13 101 16 [1,3,0,12,7,6,5,15,9,14,8,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step414821 : Forces 13 101 15 [1,3,0,12,7,6,5,0,9,14,8,2] [] Required := by
  refine splitGap ?_ step436663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370400 : Forces 13 101 14 [1,3,0,12,7,6,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step414818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414820⟩, True.intro⟩, step414821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291627 : Forces 13 101 13 [1,3,0,12,7,6,5,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step370400
  decide +kernel

theorem step414822 : Forces 13 101 15 [1,3,0,0,7,6,5,12,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414823 : Forces 13 101 15 [1,3,14,0,7,6,5,12,9,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step414824 : Forces 13 101 15 [1,3,0,14,7,6,5,12,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step414825 : Forces 13 101 15 [1,3,0,0,7,6,5,12,9,14,8,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step370401 : Forces 13 101 14 [1,3,0,0,7,6,5,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step414822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414823⟩, step414824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291628 : Forces 13 101 13 [1,3,0,0,7,6,5,12,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step370401
  decide +kernel

theorem step414826 : Forces 13 101 15 [1,3,0,0,7,6,5,0,9,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step414827 : Forces 13 101 15 [1,3,14,0,7,6,5,0,9,12,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414828 : Forces 13 101 15 [1,3,0,14,7,6,5,0,9,12,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step436666 : Forces 13 101 16 [1,3,0,0,7,6,5,14,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step436667 : Forces 13 101 16 [1,3,15,0,7,6,5,14,9,12,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step436668 : Forces 13 101 16 [1,3,0,15,7,6,5,14,9,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step414829 : Forces 13 101 15 [1,3,0,0,7,6,5,14,9,12,8,2] [] Required := by
  refine splitGap ?_ step436666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436667⟩, step436668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370402 : Forces 13 101 14 [1,3,0,0,7,6,5,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step414826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414827⟩, step414828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291629 : Forces 13 101 13 [1,3,0,0,7,6,5,0,9,12,8,2] [] Required := by
  refine advance 4 6 ?_ step370402
  decide +kernel

theorem step201274 : Forces 13 101 12 [1,3,0,0,7,6,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step291625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291626⟩, step291627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291628⟩, True.intro⟩, step291629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126997 : Forces 13 101 11 [1,3,0,0,7,6,5,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201274
  decide +kernel

theorem step69745 : Forces 13 101 10 [1,3,0,0,7,6,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126997
  decide +kernel

theorem step69746 : Forces 13 101 10 [1,3,0,0,7,6,5,0,0,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c58e18c4)] ?_
  decide +kernel

theorem step32601 : Forces 13 101 9 [1,3,0,0,7,6,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step69741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69742⟩, step69743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69744⟩, step69745⟩, step69746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14534 : Forces 13 101 8 [1,3,0,0,7,6,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32596⟩, step32597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32598⟩, step32599⟩, step32600⟩, step32601⟩, True.intro⟩
  decide +kernel

theorem step32602 : Forces 13 101 9 [1,3,0,0,0,6,5,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step32603 : Forces 13 101 9 [1,3,8,0,0,6,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step69747 : Forces 13 101 10 [1,3,0,8,0,6,5,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step69748 : Forces 13 101 10 [1,3,9,8,0,6,5,7,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step69749 : Forces 13 101 10 [1,3,0,8,9,6,5,7,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step69750 : Forces 13 101 10 [1,3,0,8,0,6,5,7,9,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step126998 : Forces 13 101 11 [1,3,0,8,0,6,5,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126999 : Forces 13 101 11 [1,3,10,8,0,6,5,7,0,9,0,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step127000 : Forces 13 101 11 [1,3,0,8,10,6,5,7,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step127001 : Forces 13 101 11 [1,3,0,8,0,6,5,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127002 : Forces 13 101 11 [1,3,0,8,0,6,5,7,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69751 : Forces 13 101 10 [1,3,0,8,0,6,5,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step126998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126999⟩, True.intro⟩, step127000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127001⟩, True.intro⟩, step127002⟩, True.intro⟩
  decide +kernel

theorem step69752 : Forces 13 101 10 [1,3,0,8,0,6,5,7,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32604 : Forces 13 101 9 [1,3,0,8,0,6,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step69747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69748⟩, True.intro⟩, step69749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69750⟩, step69751⟩, step69752⟩, True.intro⟩
  decide +kernel

theorem step32605 : Forces 13 101 9 [1,3,0,0,8,6,5,7,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step32606 : Forces 13 101 9 [1,3,0,0,0,6,5,7,8,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step69753 : Forces 13 101 10 [1,3,0,0,0,6,5,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step69754 : Forces 13 101 10 [1,3,9,0,0,6,5,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step127003 : Forces 13 101 11 [1,3,0,9,0,6,5,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127004 : Forces 13 101 11 [1,3,10,9,0,6,5,7,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step127005 : Forces 13 101 11 [1,3,0,9,10,6,5,7,0,8,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step127006 : Forces 13 101 11 [1,3,0,9,0,6,5,7,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step127007 : Forces 13 101 11 [1,3,0,9,0,6,5,7,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step69755 : Forces 13 101 10 [1,3,0,9,0,6,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step127003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127004⟩, True.intro⟩, step127005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127006⟩, True.intro⟩, step127007⟩, True.intro⟩
  decide +kernel

theorem step69756 : Forces 13 101 10 [1,3,0,0,9,6,5,7,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0624e292614929344718838c2),(588,p 0xc98b515252812938d1c318818c2),(294,p 0x64c5a8a92940d1c318818c2),(883,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step69757 : Forces 13 101 10 [1,3,0,0,0,6,5,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step69758 : Forces 13 101 10 [1,3,0,0,0,6,5,7,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32607 : Forces 13 101 9 [1,3,0,0,0,6,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step69753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69754⟩, step69755⟩, step69756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69757⟩, True.intro⟩, step69758⟩, True.intro⟩
  decide +kernel

theorem step69759 : Forces 13 101 10 [1,3,0,0,0,6,5,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step69760 : Forces 13 101 10 [1,3,9,0,0,6,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step370403 : Forces 13 101 14 [1,3,0,9,0,6,5,7,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step370404 : Forces 13 101 14 [1,3,13,9,0,6,5,7,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step414830 : Forces 13 101 15 [1,3,0,9,13,6,5,7,0,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step414831 : Forces 13 101 15 [1,3,14,9,13,6,5,7,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414832 : Forces 13 101 15 [1,3,0,9,13,6,5,7,14,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x32529224418820c2)] ?_
  decide +kernel

theorem step414833 : Forces 13 101 15 [1,3,0,9,13,6,5,7,0,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step370405 : Forces 13 101 14 [1,3,0,9,13,6,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step414830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414832⟩, step414833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414834 : Forces 13 101 15 [1,3,0,9,0,6,5,7,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414835 : Forces 13 101 15 [1,3,14,9,0,6,5,7,13,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414836 : Forces 13 101 15 [1,3,0,9,14,6,5,7,13,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step436669 : Forces 13 101 16 [1,3,0,9,0,6,5,7,13,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436670 : Forces 13 101 16 [1,3,15,9,0,6,5,7,13,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436671 : Forces 13 101 16 [1,3,0,9,15,6,5,7,13,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step414837 : Forces 13 101 15 [1,3,0,9,0,6,5,7,13,14,8,2] [] Required := by
  refine splitGap ?_ step436669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436670⟩, True.intro⟩, step436671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370406 : Forces 13 101 14 [1,3,0,9,0,6,5,7,13,0,8,2] [] Required := by
  refine splitGap ?_ step414834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414835⟩, True.intro⟩, step414836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414838 : Forces 13 101 15 [1,3,0,9,0,6,5,7,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414839 : Forces 13 101 15 [1,3,14,9,0,6,5,7,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step414840 : Forces 13 101 15 [1,3,0,9,14,6,5,7,0,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step414841 : Forces 13 101 15 [1,3,0,9,0,6,5,7,14,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step370407 : Forces 13 101 14 [1,3,0,9,0,6,5,7,0,13,8,2] [] Required := by
  refine splitGap ?_ step414838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414839⟩, True.intro⟩, step414840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291630 : Forces 13 101 13 [1,3,0,9,0,6,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step370403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370404⟩, True.intro⟩, step370405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370406⟩, step370407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201275 : Forces 13 101 12 [1,3,0,9,0,6,5,7,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step291630
  decide +kernel

theorem step127008 : Forces 13 101 11 [1,3,0,9,0,6,5,7,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step201275
  decide +kernel

theorem step69761 : Forces 13 101 10 [1,3,0,9,0,6,5,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127008
  decide +kernel

theorem step69762 : Forces 13 101 10 [1,3,0,0,9,6,5,7,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step69763 : Forces 13 101 10 [1,3,0,0,0,6,5,7,9,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step69764 : Forces 13 101 10 [1,3,0,0,0,6,5,7,0,9,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a5034b1c318818c2),(1666,p 0x264a503491c318818c2),(1667,p 0x2529162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step32608 : Forces 13 101 9 [1,3,0,0,0,6,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step69759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69760⟩, step69761⟩, step69762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69763⟩, step69764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14535 : Forces 13 101 8 [1,3,0,0,0,6,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step32602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32603⟩, step32604⟩, step32605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32606⟩, step32607⟩, step32608⟩, True.intro⟩
  decide +kernel

end Pure13L101
