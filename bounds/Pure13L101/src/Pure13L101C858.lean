import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32393 : Forces 13 101 9 [1,3,0,0,0,5,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step32394 : Forces 13 101 9 [1,3,8,0,0,5,7,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step69124 : Forces 13 101 10 [1,3,0,8,0,5,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step69125 : Forces 13 101 10 [1,3,9,8,0,5,7,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step126002 : Forces 13 101 11 [1,3,0,8,9,5,7,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step126003 : Forces 13 101 11 [1,3,10,8,9,5,7,0,6,0,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step126004 : Forces 13 101 11 [1,3,0,8,9,5,7,10,6,0,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step199943 : Forces 13 101 12 [1,3,0,8,9,5,7,0,6,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199944 : Forces 13 101 12 [1,3,11,8,9,5,7,0,6,10,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199945 : Forces 13 101 12 [1,3,0,8,9,5,7,11,6,10,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step199946 : Forces 13 101 12 [1,3,0,8,9,5,7,0,6,10,11,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step126005 : Forces 13 101 11 [1,3,0,8,9,5,7,0,6,10,0,2] [] Required := by
  refine splitGap ?_ step199943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199945⟩, True.intro⟩, True.intro⟩, step199946⟩, True.intro⟩
  decide +kernel

theorem step126006 : Forces 13 101 11 [1,3,0,8,9,5,7,0,6,0,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69126 : Forces 13 101 10 [1,3,0,8,9,5,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step126002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126004⟩, True.intro⟩, step126005⟩, step126006⟩, True.intro⟩
  decide +kernel

theorem step69127 : Forces 13 101 10 [1,3,0,8,0,5,7,9,6,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step69128 : Forces 13 101 10 [1,3,0,8,0,5,7,0,6,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step126007 : Forces 13 101 11 [1,3,0,8,0,5,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step436512 : Forces 13 101 16 [1,3,10,8,0,5,7,0,6,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step436513 : Forces 13 101 16 [1,3,10,8,15,5,7,0,6,0,9,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step436514 : Forces 13 101 16 [1,3,10,8,0,5,7,15,6,0,9,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step436515 : Forces 13 101 16 [1,3,10,8,0,5,7,0,6,15,9,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step414384 : Forces 13 101 15 [1,3,10,8,0,5,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step436512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436513⟩, True.intro⟩, True.intro⟩, step436514⟩, True.intro⟩, step436515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369493 : Forces 13 101 14 [1,3,10,8,0,5,7,0,6,0,9,2] [] Required := by
  refine advance 0 3 ?_ step414384
  decide +kernel

theorem step290130 : Forces 13 101 13 [1,3,10,8,0,5,7,0,6,0,9,2] [] Required := by
  refine advance 1 3 ?_ step369493
  decide +kernel

theorem step199947 : Forces 13 101 12 [1,3,10,8,0,5,7,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step290130
  decide +kernel

theorem step126008 : Forces 13 101 11 [1,3,10,8,0,5,7,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199947
  decide +kernel

theorem step369494 : Forces 13 101 14 [1,3,0,8,10,5,7,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369495 : Forces 13 101 14 [1,3,13,8,10,5,7,0,6,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step369496 : Forces 13 101 14 [1,3,0,8,10,5,7,13,6,0,9,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step369497 : Forces 13 101 14 [1,3,0,8,10,5,7,0,6,13,9,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step290131 : Forces 13 101 13 [1,3,0,8,10,5,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step369494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369496⟩, True.intro⟩, step369497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199948 : Forces 13 101 12 [1,3,0,8,10,5,7,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step290131
  decide +kernel

theorem step126009 : Forces 13 101 11 [1,3,0,8,10,5,7,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199948
  decide +kernel

theorem step369498 : Forces 13 101 14 [1,3,0,8,0,5,7,10,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369499 : Forces 13 101 14 [1,3,13,8,0,5,7,10,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step369500 : Forces 13 101 14 [1,3,0,8,13,5,7,10,6,0,9,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step369501 : Forces 13 101 14 [1,3,0,8,0,5,7,10,6,13,9,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step290132 : Forces 13 101 13 [1,3,0,8,0,5,7,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step369498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369499⟩, True.intro⟩, step369500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199949 : Forces 13 101 12 [1,3,0,8,0,5,7,10,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step290132
  decide +kernel

theorem step126010 : Forces 13 101 11 [1,3,0,8,0,5,7,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199949
  decide +kernel

theorem step369502 : Forces 13 101 14 [1,3,0,8,0,5,7,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369503 : Forces 13 101 14 [1,3,13,8,0,5,7,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step369504 : Forces 13 101 14 [1,3,0,8,13,5,7,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step369505 : Forces 13 101 14 [1,3,0,8,0,5,7,13,6,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290133 : Forces 13 101 13 [1,3,0,8,0,5,7,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step369502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369503⟩, True.intro⟩, step369504⟩, True.intro⟩, True.intro⟩, step369505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199950 : Forces 13 101 12 [1,3,0,8,0,5,7,0,6,10,9,2] [] Required := by
  refine advance 5 7 ?_ step290133
  decide +kernel

theorem step126011 : Forces 13 101 11 [1,3,0,8,0,5,7,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199950
  decide +kernel

theorem step69129 : Forces 13 101 10 [1,3,0,8,0,5,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step126007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126008⟩, True.intro⟩, step126009⟩, True.intro⟩, True.intro⟩, step126010⟩, True.intro⟩, step126011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32395 : Forces 13 101 9 [1,3,0,8,0,5,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69125⟩, True.intro⟩, step69126⟩, True.intro⟩, True.intro⟩, step69127⟩, True.intro⟩, step69128⟩, step69129⟩, True.intro⟩
  decide +kernel

theorem step69130 : Forces 13 101 10 [1,3,0,0,8,5,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step69131 : Forces 13 101 10 [1,3,9,0,8,5,7,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69132 : Forces 13 101 10 [1,3,0,9,8,5,7,0,6,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step69133 : Forces 13 101 10 [1,3,0,0,8,5,7,9,6,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step126012 : Forces 13 101 11 [1,3,0,0,8,5,7,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126013 : Forces 13 101 11 [1,3,10,0,8,5,7,0,6,9,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step199951 : Forces 13 101 12 [1,3,0,10,8,5,7,0,6,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199952 : Forces 13 101 12 [1,3,11,10,8,5,7,0,6,9,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step199953 : Forces 13 101 12 [1,3,0,10,8,5,7,11,6,9,0,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step199954 : Forces 13 101 12 [1,3,0,10,8,5,7,0,6,9,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step126014 : Forces 13 101 11 [1,3,0,10,8,5,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step199951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199953⟩, True.intro⟩, True.intro⟩, step199954⟩, True.intro⟩
  decide +kernel

theorem step126015 : Forces 13 101 11 [1,3,0,0,8,5,7,10,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126016 : Forces 13 101 11 [1,3,0,0,8,5,7,0,6,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69134 : Forces 13 101 10 [1,3,0,0,8,5,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step126012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126013⟩, step126014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126015⟩, True.intro⟩, True.intro⟩, step126016⟩, True.intro⟩
  decide +kernel

theorem step126017 : Forces 13 101 11 [1,3,0,0,8,5,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step126018 : Forces 13 101 11 [1,3,10,0,8,5,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step414385 : Forces 13 101 15 [1,3,0,10,8,5,7,0,6,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414386 : Forces 13 101 15 [1,3,14,10,8,5,7,0,6,0,9,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step414387 : Forces 13 101 15 [1,3,0,10,8,5,7,14,6,0,9,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step414388 : Forces 13 101 15 [1,3,0,10,8,5,7,0,6,14,9,2] [] Required := by
  refine collision 3 6 9 11 23 ?_
  decide +kernel

theorem step369506 : Forces 13 101 14 [1,3,0,10,8,5,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step414385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414387⟩, True.intro⟩, step414388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290134 : Forces 13 101 13 [1,3,0,10,8,5,7,0,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step369506
  decide +kernel

theorem step199955 : Forces 13 101 12 [1,3,0,10,8,5,7,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step290134
  decide +kernel

theorem step126019 : Forces 13 101 11 [1,3,0,10,8,5,7,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199955
  decide +kernel

theorem step126020 : Forces 13 101 11 [1,3,0,0,8,5,7,10,6,0,9,2] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step414389 : Forces 13 101 15 [1,3,0,0,8,5,7,0,6,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step414390 : Forces 13 101 15 [1,3,14,0,8,5,7,0,6,10,9,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step414391 : Forces 13 101 15 [1,3,0,14,8,5,7,0,6,10,9,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step414392 : Forces 13 101 15 [1,3,0,0,8,5,7,14,6,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step369507 : Forces 13 101 14 [1,3,0,0,8,5,7,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step414389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414390⟩, step414391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290135 : Forces 13 101 13 [1,3,0,0,8,5,7,0,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step369507
  decide +kernel

theorem step199956 : Forces 13 101 12 [1,3,0,0,8,5,7,0,6,10,9,2] [] Required := by
  refine advance 5 7 ?_ step290135
  decide +kernel

theorem step126021 : Forces 13 101 11 [1,3,0,0,8,5,7,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199956
  decide +kernel

theorem step69135 : Forces 13 101 10 [1,3,0,0,8,5,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step126017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126018⟩, step126019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126020⟩, True.intro⟩, step126021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32396 : Forces 13 101 9 [1,3,0,0,8,5,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69131⟩, step69132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69133⟩, True.intro⟩, step69134⟩, step69135⟩, True.intro⟩
  decide +kernel

theorem step32397 : Forces 13 101 9 [1,3,0,0,0,5,7,8,6,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step69136 : Forces 13 101 10 [1,3,0,0,0,5,7,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step69137 : Forces 13 101 10 [1,3,9,0,0,5,7,0,6,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69138 : Forces 13 101 10 [1,3,0,9,0,5,7,0,6,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69139 : Forces 13 101 10 [1,3,0,0,9,5,7,0,6,8,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69140 : Forces 13 101 10 [1,3,0,0,0,5,7,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step126022 : Forces 13 101 11 [1,3,0,0,0,5,7,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step126023 : Forces 13 101 11 [1,3,10,0,0,5,7,0,6,8,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step369508 : Forces 13 101 14 [1,3,0,10,0,5,7,0,6,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369509 : Forces 13 101 14 [1,3,13,10,0,5,7,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369510 : Forces 13 101 14 [1,3,0,10,13,5,7,0,6,8,9,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step369511 : Forces 13 101 14 [1,3,0,10,0,5,7,13,6,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step290136 : Forces 13 101 13 [1,3,0,10,0,5,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step369508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369509⟩, True.intro⟩, step369510⟩, True.intro⟩, True.intro⟩, step369511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199957 : Forces 13 101 12 [1,3,0,10,0,5,7,0,6,8,9,2] [] Required := by
  refine advance 5 7 ?_ step290136
  decide +kernel

theorem step126024 : Forces 13 101 11 [1,3,0,10,0,5,7,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199957
  decide +kernel

theorem step126025 : Forces 13 101 11 [1,3,0,0,10,5,7,0,6,8,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step126026 : Forces 13 101 11 [1,3,0,0,0,5,7,10,6,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step69141 : Forces 13 101 10 [1,3,0,0,0,5,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step126022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126023⟩, step126024⟩, step126025⟩, True.intro⟩, True.intro⟩, step126026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32398 : Forces 13 101 9 [1,3,0,0,0,5,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step69136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69137⟩, step69138⟩, step69139⟩, True.intro⟩, True.intro⟩, step69140⟩, True.intro⟩, True.intro⟩, step69141⟩, True.intro⟩
  decide +kernel

theorem step69142 : Forces 13 101 10 [1,3,0,0,0,5,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step69143 : Forces 13 101 10 [1,3,9,0,0,5,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step199958 : Forces 13 101 12 [1,3,0,9,0,5,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step369512 : Forces 13 101 14 [1,3,11,9,0,5,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step369513 : Forces 13 101 14 [1,3,11,9,13,5,7,0,6,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step369514 : Forces 13 101 14 [1,3,11,9,0,5,7,13,6,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step369515 : Forces 13 101 14 [1,3,11,9,0,5,7,0,6,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step290137 : Forces 13 101 13 [1,3,11,9,0,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step369512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369513⟩, True.intro⟩, True.intro⟩, step369514⟩, True.intro⟩, step369515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199959 : Forces 13 101 12 [1,3,11,9,0,5,7,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step290137
  decide +kernel

theorem step369516 : Forces 13 101 14 [1,3,0,9,11,5,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369517 : Forces 13 101 14 [1,3,13,9,11,5,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step369518 : Forces 13 101 14 [1,3,0,9,11,5,7,13,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369519 : Forces 13 101 14 [1,3,0,9,11,5,7,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step290138 : Forces 13 101 13 [1,3,0,9,11,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step369516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369518⟩, True.intro⟩, step369519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199960 : Forces 13 101 12 [1,3,0,9,11,5,7,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step290138
  decide +kernel

theorem step369520 : Forces 13 101 14 [1,3,0,9,0,5,7,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369521 : Forces 13 101 14 [1,3,13,9,0,5,7,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step369522 : Forces 13 101 14 [1,3,0,9,13,5,7,11,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step369523 : Forces 13 101 14 [1,3,0,9,0,5,7,11,6,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step290139 : Forces 13 101 13 [1,3,0,9,0,5,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step369520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369521⟩, True.intro⟩, step369522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199961 : Forces 13 101 12 [1,3,0,9,0,5,7,11,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step290139
  decide +kernel

theorem step369524 : Forces 13 101 14 [1,3,0,9,0,5,7,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369525 : Forces 13 101 14 [1,3,13,9,0,5,7,0,6,11,8,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step369526 : Forces 13 101 14 [1,3,0,9,13,5,7,0,6,11,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step369527 : Forces 13 101 14 [1,3,0,9,0,5,7,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290140 : Forces 13 101 13 [1,3,0,9,0,5,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step369524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369525⟩, True.intro⟩, step369526⟩, True.intro⟩, True.intro⟩, step369527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199962 : Forces 13 101 12 [1,3,0,9,0,5,7,0,6,11,8,2] [] Required := by
  refine advance 5 7 ?_ step290140
  decide +kernel

theorem step126027 : Forces 13 101 11 [1,3,0,9,0,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step199958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199959⟩, True.intro⟩, step199960⟩, True.intro⟩, True.intro⟩, step199961⟩, True.intro⟩, step199962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69144 : Forces 13 101 10 [1,3,0,9,0,5,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126027
  decide +kernel

theorem step199963 : Forces 13 101 12 [1,3,0,0,9,5,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step199964 : Forces 13 101 12 [1,3,11,0,9,5,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step369528 : Forces 13 101 14 [1,3,0,11,9,5,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369529 : Forces 13 101 14 [1,3,13,11,9,5,7,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step369530 : Forces 13 101 14 [1,3,0,11,9,5,7,13,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369531 : Forces 13 101 14 [1,3,0,11,9,5,7,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step290141 : Forces 13 101 13 [1,3,0,11,9,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step369528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369530⟩, True.intro⟩, step369531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199965 : Forces 13 101 12 [1,3,0,11,9,5,7,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step290141
  decide +kernel

theorem step369532 : Forces 13 101 14 [1,3,0,0,9,5,7,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369533 : Forces 13 101 14 [1,3,13,0,9,5,7,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step369534 : Forces 13 101 14 [1,3,0,13,9,5,7,11,6,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step369535 : Forces 13 101 14 [1,3,0,0,9,5,7,11,6,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step290142 : Forces 13 101 13 [1,3,0,0,9,5,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step369532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369533⟩, step369534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199966 : Forces 13 101 12 [1,3,0,0,9,5,7,11,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step290142
  decide +kernel

theorem step199967 : Forces 13 101 12 [1,3,0,0,9,5,7,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step126028 : Forces 13 101 11 [1,3,0,0,9,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step199963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199964⟩, step199965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199966⟩, True.intro⟩, step199967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69145 : Forces 13 101 10 [1,3,0,0,9,5,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126028
  decide +kernel

theorem step199968 : Forces 13 101 12 [1,3,0,0,0,5,7,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step199969 : Forces 13 101 12 [1,3,11,0,0,5,7,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step369536 : Forces 13 101 14 [1,3,0,11,0,5,7,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369537 : Forces 13 101 14 [1,3,13,11,0,5,7,9,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step414393 : Forces 13 101 15 [1,3,0,11,13,5,7,9,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414394 : Forces 13 101 15 [1,3,14,11,13,5,7,9,6,0,8,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step414395 : Forces 13 101 15 [1,3,0,11,13,5,7,9,6,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step369538 : Forces 13 101 14 [1,3,0,11,13,5,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step414393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369539 : Forces 13 101 14 [1,3,0,11,0,5,7,9,6,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step290143 : Forces 13 101 13 [1,3,0,11,0,5,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step369536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369537⟩, True.intro⟩, step369538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199970 : Forces 13 101 12 [1,3,0,11,0,5,7,9,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step290143
  decide +kernel

theorem step199971 : Forces 13 101 12 [1,3,0,0,11,5,7,9,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step199972 : Forces 13 101 12 [1,3,0,0,0,5,7,9,6,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step126029 : Forces 13 101 11 [1,3,0,0,0,5,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step199968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199969⟩, step199970⟩, step199971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69146 : Forces 13 101 10 [1,3,0,0,0,5,7,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126029
  decide +kernel

theorem step199973 : Forces 13 101 12 [1,3,0,0,0,5,7,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step199974 : Forces 13 101 12 [1,3,11,0,0,5,7,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step369540 : Forces 13 101 14 [1,3,0,11,0,5,7,0,6,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369541 : Forces 13 101 14 [1,3,13,11,0,5,7,0,6,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369542 : Forces 13 101 14 [1,3,0,11,13,5,7,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step369543 : Forces 13 101 14 [1,3,0,11,0,5,7,13,6,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step290144 : Forces 13 101 13 [1,3,0,11,0,5,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step369540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369541⟩, True.intro⟩, step369542⟩, True.intro⟩, True.intro⟩, step369543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199975 : Forces 13 101 12 [1,3,0,11,0,5,7,0,6,9,8,2] [] Required := by
  refine advance 5 7 ?_ step290144
  decide +kernel

theorem step199976 : Forces 13 101 12 [1,3,0,0,11,5,7,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step199977 : Forces 13 101 12 [1,3,0,0,0,5,7,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126030 : Forces 13 101 11 [1,3,0,0,0,5,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step199973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199974⟩, step199975⟩, step199976⟩, True.intro⟩, True.intro⟩, step199977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69147 : Forces 13 101 10 [1,3,0,0,0,5,7,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126030
  decide +kernel

theorem step32399 : Forces 13 101 9 [1,3,0,0,0,5,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step69142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69143⟩, step69144⟩, step69145⟩, True.intro⟩, True.intro⟩, step69146⟩, True.intro⟩, step69147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14487 : Forces 13 101 8 [1,3,0,0,0,5,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32394⟩, step32395⟩, step32396⟩, True.intro⟩, True.intro⟩, step32397⟩, True.intro⟩, step32398⟩, step32399⟩, True.intro⟩
  decide +kernel

theorem step32400 : Forces 13 101 9 [1,3,0,0,0,5,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69148 : Forces 13 101 10 [1,3,8,0,0,5,0,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step69149 : Forces 13 101 10 [1,3,8,9,0,5,0,7,6,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step69150 : Forces 13 101 10 [1,3,8,0,9,5,0,7,6,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step69151 : Forces 13 101 10 [1,3,8,0,0,5,9,7,6,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step69152 : Forces 13 101 10 [1,3,8,0,0,5,0,7,6,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41852082902),(1,p 0xc98b51120e61a48841842082102),(2,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step69153 : Forces 13 101 10 [1,3,8,0,0,5,0,7,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32401 : Forces 13 101 9 [1,3,8,0,0,5,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step69148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69149⟩, step69150⟩, True.intro⟩, step69151⟩, True.intro⟩, True.intro⟩, step69152⟩, step69153⟩, True.intro⟩
  decide +kernel

theorem step69154 : Forces 13 101 10 [1,3,0,8,0,5,0,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69155 : Forces 13 101 10 [1,3,9,8,0,5,0,7,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step69156 : Forces 13 101 10 [1,3,0,8,9,5,0,7,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step69157 : Forces 13 101 10 [1,3,0,8,0,5,9,7,6,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step69158 : Forces 13 101 10 [1,3,0,8,0,5,0,7,6,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step126031 : Forces 13 101 11 [1,3,0,8,0,5,0,7,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126032 : Forces 13 101 11 [1,3,10,8,0,5,0,7,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step290145 : Forces 13 101 13 [1,3,0,8,10,5,0,7,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290146 : Forces 13 101 13 [1,3,12,8,10,5,0,7,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290147 : Forces 13 101 13 [1,3,0,8,10,5,12,7,6,0,9,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step290148 : Forces 13 101 13 [1,3,0,8,10,5,0,7,6,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step199978 : Forces 13 101 12 [1,3,0,8,10,5,0,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step290145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290147⟩, True.intro⟩, True.intro⟩, step290148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126033 : Forces 13 101 11 [1,3,0,8,10,5,0,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199978
  decide +kernel

theorem step290149 : Forces 13 101 13 [1,3,0,8,0,5,10,7,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290150 : Forces 13 101 13 [1,3,12,8,0,5,10,7,6,0,9,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step290151 : Forces 13 101 13 [1,3,0,8,12,5,10,7,6,0,9,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step290152 : Forces 13 101 13 [1,3,0,8,0,5,10,7,6,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step199979 : Forces 13 101 12 [1,3,0,8,0,5,10,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step290149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290150⟩, True.intro⟩, step290151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126034 : Forces 13 101 11 [1,3,0,8,0,5,10,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199979
  decide +kernel

theorem step126035 : Forces 13 101 11 [1,3,0,8,0,5,0,7,6,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step69159 : Forces 13 101 10 [1,3,0,8,0,5,0,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step126031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126032⟩, True.intro⟩, step126033⟩, True.intro⟩, step126034⟩, True.intro⟩, True.intro⟩, step126035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32402 : Forces 13 101 9 [1,3,0,8,0,5,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step69154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69155⟩, True.intro⟩, step69156⟩, True.intro⟩, step69157⟩, True.intro⟩, True.intro⟩, step69158⟩, step69159⟩, True.intro⟩
  decide +kernel

theorem step32403 : Forces 13 101 9 [1,3,0,0,8,5,0,7,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step32404 : Forces 13 101 9 [1,3,0,0,0,5,8,7,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step32405 : Forces 13 101 9 [1,3,0,0,0,5,0,7,6,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step69160 : Forces 13 101 10 [1,3,0,0,0,5,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69161 : Forces 13 101 10 [1,3,9,0,0,5,0,7,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step199980 : Forces 13 101 12 [1,3,0,9,0,5,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290153 : Forces 13 101 13 [1,3,11,9,0,5,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290154 : Forces 13 101 13 [1,3,11,9,12,5,0,7,6,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step290155 : Forces 13 101 13 [1,3,11,9,0,5,12,7,6,0,8,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step290156 : Forces 13 101 13 [1,3,11,9,0,5,0,7,6,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step199981 : Forces 13 101 12 [1,3,11,9,0,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step290153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290154⟩, True.intro⟩, step290155⟩, True.intro⟩, True.intro⟩, step290156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290157 : Forces 13 101 13 [1,3,0,9,11,5,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290158 : Forces 13 101 13 [1,3,12,9,11,5,0,7,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290159 : Forces 13 101 13 [1,3,0,9,11,5,12,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step290160 : Forces 13 101 13 [1,3,0,9,11,5,0,7,6,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step199982 : Forces 13 101 12 [1,3,0,9,11,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step290157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290159⟩, True.intro⟩, True.intro⟩, step290160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290161 : Forces 13 101 13 [1,3,0,9,0,5,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290162 : Forces 13 101 13 [1,3,12,9,0,5,11,7,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step290163 : Forces 13 101 13 [1,3,0,9,12,5,11,7,6,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step290164 : Forces 13 101 13 [1,3,0,9,0,5,11,7,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step199983 : Forces 13 101 12 [1,3,0,9,0,5,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step290161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290162⟩, True.intro⟩, step290163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199984 : Forces 13 101 12 [1,3,0,9,0,5,0,7,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step126036 : Forces 13 101 11 [1,3,0,9,0,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step199980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199981⟩, True.intro⟩, step199982⟩, True.intro⟩, step199983⟩, True.intro⟩, True.intro⟩, step199984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69162 : Forces 13 101 10 [1,3,0,9,0,5,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126036
  decide +kernel

theorem step199985 : Forces 13 101 12 [1,3,0,0,9,5,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199986 : Forces 13 101 12 [1,3,11,0,9,5,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step290165 : Forces 13 101 13 [1,3,0,11,9,5,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290166 : Forces 13 101 13 [1,3,12,11,9,5,0,7,6,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step290167 : Forces 13 101 13 [1,3,0,11,9,5,12,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step290168 : Forces 13 101 13 [1,3,0,11,9,5,0,7,6,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step199987 : Forces 13 101 12 [1,3,0,11,9,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step290165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290167⟩, True.intro⟩, True.intro⟩, step290168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290169 : Forces 13 101 13 [1,3,0,0,9,5,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290170 : Forces 13 101 13 [1,3,12,0,9,5,11,7,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290171 : Forces 13 101 13 [1,3,0,12,9,5,11,7,6,0,8,2] [] Required := by
  refine priced 9998 [(513,p 0x19314918a40c51c5a8c3c618830c2),(256,p 0xc98a48c5205a8e3c618830c2)] ?_
  decide +kernel

theorem step290172 : Forces 13 101 13 [1,3,0,0,9,5,11,7,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step199988 : Forces 13 101 12 [1,3,0,0,9,5,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step290169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290170⟩, step290171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290173 : Forces 13 101 13 [1,3,0,0,9,5,0,7,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290174 : Forces 13 101 13 [1,3,12,0,9,5,0,7,6,11,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step290175 : Forces 13 101 13 [1,3,0,12,9,5,0,7,6,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step290176 : Forces 13 101 13 [1,3,0,0,9,5,12,7,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step199989 : Forces 13 101 12 [1,3,0,0,9,5,0,7,6,11,8,2] [] Required := by
  refine splitGap ?_ step290173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290174⟩, step290175⟩, True.intro⟩, True.intro⟩, step290176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126037 : Forces 13 101 11 [1,3,0,0,9,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step199985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199986⟩, step199987⟩, True.intro⟩, True.intro⟩, step199988⟩, True.intro⟩, True.intro⟩, step199989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69163 : Forces 13 101 10 [1,3,0,0,9,5,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126037
  decide +kernel

theorem step199990 : Forces 13 101 12 [1,3,0,0,0,5,9,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step199991 : Forces 13 101 12 [1,3,11,0,0,5,9,7,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290177 : Forces 13 101 13 [1,3,0,11,0,5,9,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290178 : Forces 13 101 13 [1,3,12,11,0,5,9,7,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step290179 : Forces 13 101 13 [1,3,0,11,12,5,9,7,6,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step290180 : Forces 13 101 13 [1,3,0,11,0,5,9,7,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step199992 : Forces 13 101 12 [1,3,0,11,0,5,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step290177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290178⟩, True.intro⟩, step290179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199993 : Forces 13 101 12 [1,3,0,0,11,5,9,7,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step199994 : Forces 13 101 12 [1,3,0,0,0,5,9,7,6,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step126038 : Forces 13 101 11 [1,3,0,0,0,5,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step199990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199991⟩, step199992⟩, step199993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69164 : Forces 13 101 10 [1,3,0,0,0,5,9,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126038
  decide +kernel

theorem step69165 : Forces 13 101 10 [1,3,0,0,0,5,0,7,6,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step32406 : Forces 13 101 9 [1,3,0,0,0,5,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step69160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69161⟩, step69162⟩, step69163⟩, True.intro⟩, step69164⟩, True.intro⟩, True.intro⟩, step69165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14488 : Forces 13 101 8 [1,3,0,0,0,5,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step32400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32401⟩, step32402⟩, step32403⟩, True.intro⟩, step32404⟩, True.intro⟩, True.intro⟩, step32405⟩, step32406⟩, True.intro⟩
  decide +kernel

end Pure13L101
