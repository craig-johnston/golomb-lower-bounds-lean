import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44885 : Forces 13 101 9 [2,1,0,0,0,0,5,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44886 : Forces 13 101 9 [2,1,8,0,0,0,5,0,7,0,6,4] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c9a268a41852082902),(790,p 0x3262924c941c89e58841842082102),(263,p 0x3252924c941c89e58841842082102),(526,p 0x529421081a294a),(527,p 0x294a)] ?_
  decide +kernel

theorem step92537 : Forces 13 101 10 [2,1,0,8,0,0,5,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92538 : Forces 13 101 10 [2,1,9,8,0,0,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237597 : Forces 13 101 12 [2,1,0,8,9,0,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237598 : Forces 13 101 12 [2,1,11,8,9,0,5,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333004 : Forces 13 101 13 [2,1,0,8,9,11,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333005 : Forces 13 101 13 [2,1,12,8,9,11,5,0,7,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step333006 : Forces 13 101 13 [2,1,0,8,9,11,5,12,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step333007 : Forces 13 101 13 [2,1,0,8,9,11,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step237599 : Forces 13 101 12 [2,1,0,8,9,11,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step333004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333006⟩, True.intro⟩, step333007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237600 : Forces 13 101 12 [2,1,0,8,9,0,5,11,7,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step237601 : Forces 13 101 12 [2,1,0,8,9,0,5,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155696 : Forces 13 101 11 [2,1,0,8,9,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237598⟩, True.intro⟩, True.intro⟩, step237599⟩, True.intro⟩, step237600⟩, True.intro⟩, step237601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92539 : Forces 13 101 10 [2,1,0,8,9,0,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155696
  decide +kernel

theorem step237602 : Forces 13 101 12 [2,1,0,8,0,9,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237603 : Forces 13 101 12 [2,1,11,8,0,9,5,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step333008 : Forces 13 101 13 [2,1,0,8,11,9,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333009 : Forces 13 101 13 [2,1,12,8,11,9,5,0,7,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step333010 : Forces 13 101 13 [2,1,0,8,11,9,5,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step333011 : Forces 13 101 13 [2,1,0,8,11,9,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step237604 : Forces 13 101 12 [2,1,0,8,11,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step333008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333010⟩, True.intro⟩, step333011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333012 : Forces 13 101 13 [2,1,0,8,0,9,5,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333013 : Forces 13 101 13 [2,1,12,8,0,9,5,11,7,0,6,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step333014 : Forces 13 101 13 [2,1,0,8,12,9,5,11,7,0,6,4] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step333015 : Forces 13 101 13 [2,1,0,8,0,9,5,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step237605 : Forces 13 101 12 [2,1,0,8,0,9,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step333012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333013⟩, True.intro⟩, step333014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237606 : Forces 13 101 12 [2,1,0,8,0,9,5,0,7,11,6,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155697 : Forces 13 101 11 [2,1,0,8,0,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237603⟩, True.intro⟩, step237604⟩, True.intro⟩, True.intro⟩, step237605⟩, True.intro⟩, step237606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92540 : Forces 13 101 10 [2,1,0,8,0,9,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155697
  decide +kernel

theorem step92541 : Forces 13 101 10 [2,1,0,8,0,0,5,9,7,0,6,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc98a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step92542 : Forces 13 101 10 [2,1,0,8,0,0,5,0,7,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44887 : Forces 13 101 9 [2,1,0,8,0,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step92537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92538⟩, True.intro⟩, step92539⟩, step92540⟩, True.intro⟩, step92541⟩, True.intro⟩, step92542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92543 : Forces 13 101 10 [2,1,0,0,8,0,5,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92544 : Forces 13 101 10 [2,1,9,0,8,0,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237607 : Forces 13 101 12 [2,1,0,9,8,0,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237608 : Forces 13 101 12 [2,1,11,9,8,0,5,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step333016 : Forces 13 101 13 [2,1,0,9,8,11,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333017 : Forces 13 101 13 [2,1,12,9,8,11,5,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step333018 : Forces 13 101 13 [2,1,0,9,8,11,5,12,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333019 : Forces 13 101 13 [2,1,0,9,8,11,5,0,7,12,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step237609 : Forces 13 101 12 [2,1,0,9,8,11,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step333016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333018⟩, True.intro⟩, step333019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237610 : Forces 13 101 12 [2,1,0,9,8,0,5,11,7,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step237611 : Forces 13 101 12 [2,1,0,9,8,0,5,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155698 : Forces 13 101 11 [2,1,0,9,8,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237608⟩, True.intro⟩, True.intro⟩, step237609⟩, True.intro⟩, step237610⟩, True.intro⟩, step237611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92545 : Forces 13 101 10 [2,1,0,9,8,0,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155698
  decide +kernel

theorem step237612 : Forces 13 101 12 [2,1,0,0,8,9,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237613 : Forces 13 101 12 [2,1,11,0,8,9,5,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step333020 : Forces 13 101 13 [2,1,0,11,8,9,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333021 : Forces 13 101 13 [2,1,12,11,8,9,5,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step333022 : Forces 13 101 13 [2,1,0,11,8,9,5,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step333023 : Forces 13 101 13 [2,1,0,11,8,9,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237614 : Forces 13 101 12 [2,1,0,11,8,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step333020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333022⟩, True.intro⟩, step333023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333024 : Forces 13 101 13 [2,1,0,0,8,9,5,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333025 : Forces 13 101 13 [2,1,12,0,8,9,5,11,7,0,6,4] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step333026 : Forces 13 101 13 [2,1,0,12,8,9,5,11,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333027 : Forces 13 101 13 [2,1,0,0,8,9,5,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237615 : Forces 13 101 12 [2,1,0,0,8,9,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step333024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333025⟩, step333026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237616 : Forces 13 101 12 [2,1,0,0,8,9,5,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step155699 : Forces 13 101 11 [2,1,0,0,8,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237613⟩, step237614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237615⟩, True.intro⟩, step237616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92546 : Forces 13 101 10 [2,1,0,0,8,9,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155699
  decide +kernel

theorem step92547 : Forces 13 101 10 [2,1,0,0,8,0,5,9,7,0,6,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step237617 : Forces 13 101 12 [2,1,0,0,8,0,5,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step237618 : Forces 13 101 12 [2,1,11,0,8,0,5,0,7,9,6,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step237619 : Forces 13 101 12 [2,1,0,11,8,0,5,0,7,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step237620 : Forces 13 101 12 [2,1,0,0,8,11,5,0,7,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step237621 : Forces 13 101 12 [2,1,0,0,8,0,5,11,7,9,6,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step155700 : Forces 13 101 11 [2,1,0,0,8,0,5,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step237617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237618⟩, step237619⟩, True.intro⟩, step237620⟩, True.intro⟩, step237621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92548 : Forces 13 101 10 [2,1,0,0,8,0,5,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155700
  decide +kernel

theorem step44888 : Forces 13 101 9 [2,1,0,0,8,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step92543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92544⟩, step92545⟩, True.intro⟩, step92546⟩, True.intro⟩, step92547⟩, True.intro⟩, step92548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92549 : Forces 13 101 10 [2,1,0,0,0,8,5,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step92550 : Forces 13 101 10 [2,1,9,0,0,8,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237622 : Forces 13 101 12 [2,1,0,9,0,8,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237623 : Forces 13 101 12 [2,1,11,9,0,8,5,0,7,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step333028 : Forces 13 101 13 [2,1,0,9,11,8,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333029 : Forces 13 101 13 [2,1,12,9,11,8,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step333030 : Forces 13 101 13 [2,1,0,9,11,8,5,12,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step333031 : Forces 13 101 13 [2,1,0,9,11,8,5,0,7,12,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step237624 : Forces 13 101 12 [2,1,0,9,11,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step333028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333030⟩, True.intro⟩, step333031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237625 : Forces 13 101 12 [2,1,0,9,0,8,5,11,7,0,6,4] [] Required := by
  refine priced 10002 [(196,p 0xc98a48c520628e2d462649483c718838c2),(196,p 0x326292294822394824418820c2),(981,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step237626 : Forces 13 101 12 [2,1,0,9,0,8,5,0,7,11,6,4] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155701 : Forces 13 101 11 [2,1,0,9,0,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237623⟩, True.intro⟩, step237624⟩, True.intro⟩, True.intro⟩, step237625⟩, True.intro⟩, step237626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92551 : Forces 13 101 10 [2,1,0,9,0,8,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155701
  decide +kernel

theorem step237627 : Forces 13 101 12 [2,1,0,0,9,8,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237628 : Forces 13 101 12 [2,1,11,0,9,8,5,0,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step333032 : Forces 13 101 13 [2,1,0,11,9,8,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333033 : Forces 13 101 13 [2,1,12,11,9,8,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step333034 : Forces 13 101 13 [2,1,0,11,9,8,5,12,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step333035 : Forces 13 101 13 [2,1,0,11,9,8,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237629 : Forces 13 101 12 [2,1,0,11,9,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step333032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333034⟩, True.intro⟩, step333035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333036 : Forces 13 101 13 [2,1,0,0,9,8,5,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333037 : Forces 13 101 13 [2,1,12,0,9,8,5,11,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step333038 : Forces 13 101 13 [2,1,0,12,9,8,5,11,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333039 : Forces 13 101 13 [2,1,0,0,9,8,5,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237630 : Forces 13 101 12 [2,1,0,0,9,8,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step333036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333037⟩, step333038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237631 : Forces 13 101 12 [2,1,0,0,9,8,5,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step155702 : Forces 13 101 11 [2,1,0,0,9,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237628⟩, step237629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237630⟩, True.intro⟩, step237631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92552 : Forces 13 101 10 [2,1,0,0,9,8,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155702
  decide +kernel

theorem step92553 : Forces 13 101 10 [2,1,0,0,0,8,5,9,7,0,6,4] [] Required := by
  refine priced 10002 [(952,p 0x64c524529044f24418820c2),(477,p 0x3262923cd24418820c2),(476,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92554 : Forces 13 101 10 [2,1,0,0,0,8,5,0,7,9,6,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44889 : Forces 13 101 9 [2,1,0,0,0,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step92549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92550⟩, step92551⟩, step92552⟩, True.intro⟩, True.intro⟩, step92553⟩, True.intro⟩, step92554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44890 : Forces 13 101 9 [2,1,0,0,0,0,5,8,7,0,6,4] [] Required := by
  refine priced 9999 [(278,p 0x326292314816a3934cf2c518828c2),(139,p 0x326292314816a39344f2c518828c2),(416,p 0x3262922d4814a39344f2c518828c2),(278,p 0xc96a4933cb24418820c2),(278,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step44891 : Forces 13 101 9 [2,1,0,0,0,0,5,0,7,8,6,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step19902 : Forces 13 101 8 [2,1,0,0,0,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step44885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44886⟩, step44887⟩, step44888⟩, step44889⟩, True.intro⟩, step44890⟩, True.intro⟩, step44891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44892 : Forces 13 101 9 [2,1,0,0,0,0,5,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44893 : Forces 13 101 9 [2,1,8,0,0,0,5,0,0,7,6,4] [] Required := by
  refine priced 10001 [(482,p 0x194c841c79e58841842082102),(964,p 0x154c841c79a58841842082102),(120,p 0x154c841c79a2108),(603,p 0x1544841c79a2108),(964,p 0x1544841c7962108),(120,p 0x1544841c6962108),(964,p 0x1344841c6962108)] ?_
  decide +kernel

theorem step92555 : Forces 13 101 10 [2,1,0,8,0,0,5,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92556 : Forces 13 101 10 [2,1,9,8,0,0,5,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92557 : Forces 13 101 10 [2,1,0,8,9,0,5,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step237632 : Forces 13 101 12 [2,1,0,8,0,9,5,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237633 : Forces 13 101 12 [2,1,11,8,0,9,5,0,0,7,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step333040 : Forces 13 101 13 [2,1,0,8,11,9,5,0,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step333041 : Forces 13 101 13 [2,1,12,8,11,9,5,0,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333042 : Forces 13 101 13 [2,1,0,8,11,9,5,12,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step333043 : Forces 13 101 13 [2,1,0,8,11,9,5,0,12,7,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step237634 : Forces 13 101 12 [2,1,0,8,11,9,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step333040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333042⟩, step333043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333044 : Forces 13 101 13 [2,1,0,8,0,9,5,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333045 : Forces 13 101 13 [2,1,12,8,0,9,5,11,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443243 : Forces 13 101 16 [2,1,0,8,12,9,5,11,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443244 : Forces 13 101 16 [2,1,15,8,12,9,5,11,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step443245 : Forces 13 101 16 [2,1,0,8,12,9,5,11,15,7,6,4] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step429046 : Forces 13 101 15 [2,1,0,8,12,9,5,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step443243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395887 : Forces 13 101 14 [2,1,0,8,12,9,5,11,0,7,6,4] [] Required := by
  refine advance 5 7 ?_ step429046
  decide +kernel

theorem step333046 : Forces 13 101 13 [2,1,0,8,12,9,5,11,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395887
  decide +kernel

theorem step333047 : Forces 13 101 13 [2,1,0,8,0,9,5,11,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step237635 : Forces 13 101 12 [2,1,0,8,0,9,5,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step333044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333045⟩, True.intro⟩, step333046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237636 : Forces 13 101 12 [2,1,0,8,0,9,5,0,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155703 : Forces 13 101 11 [2,1,0,8,0,9,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step237632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237633⟩, True.intro⟩, step237634⟩, True.intro⟩, True.intro⟩, step237635⟩, step237636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92558 : Forces 13 101 10 [2,1,0,8,0,9,5,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155703
  decide +kernel

theorem step237637 : Forces 13 101 12 [2,1,0,8,0,0,5,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237638 : Forces 13 101 12 [2,1,11,8,0,0,5,9,0,7,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step333048 : Forces 13 101 13 [2,1,0,8,11,0,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333049 : Forces 13 101 13 [2,1,12,8,11,0,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333050 : Forces 13 101 13 [2,1,0,8,11,12,5,9,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step333051 : Forces 13 101 13 [2,1,0,8,11,0,5,9,12,7,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step237639 : Forces 13 101 12 [2,1,0,8,11,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step333048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333049⟩, True.intro⟩, True.intro⟩, step333050⟩, True.intro⟩, True.intro⟩, step333051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333052 : Forces 13 101 13 [2,1,0,8,0,11,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333053 : Forces 13 101 13 [2,1,12,8,0,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443246 : Forces 13 101 16 [2,1,0,8,12,11,5,9,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443247 : Forces 13 101 16 [2,1,15,8,12,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step443248 : Forces 13 101 16 [2,1,0,8,12,11,5,9,15,7,6,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step429047 : Forces 13 101 15 [2,1,0,8,12,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step443246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395888 : Forces 13 101 14 [2,1,0,8,12,11,5,9,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step429047
  decide +kernel

theorem step333054 : Forces 13 101 13 [2,1,0,8,12,11,5,9,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395888
  decide +kernel

theorem step333055 : Forces 13 101 13 [2,1,0,8,0,11,5,9,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step237640 : Forces 13 101 12 [2,1,0,8,0,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step333052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333053⟩, True.intro⟩, step333054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237641 : Forces 13 101 12 [2,1,0,8,0,0,5,9,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step155704 : Forces 13 101 11 [2,1,0,8,0,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step237637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237638⟩, True.intro⟩, step237639⟩, step237640⟩, True.intro⟩, True.intro⟩, step237641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92559 : Forces 13 101 10 [2,1,0,8,0,0,5,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155704
  decide +kernel

theorem step92560 : Forces 13 101 10 [2,1,0,8,0,0,5,0,9,7,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44894 : Forces 13 101 9 [2,1,0,8,0,0,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step92555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92556⟩, True.intro⟩, step92557⟩, step92558⟩, True.intro⟩, step92559⟩, step92560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92561 : Forces 13 101 10 [2,1,0,0,8,0,5,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92562 : Forces 13 101 10 [2,1,9,0,8,0,5,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92563 : Forces 13 101 10 [2,1,0,9,8,0,5,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step92564 : Forces 13 101 10 [2,1,0,0,8,9,5,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step237642 : Forces 13 101 12 [2,1,0,0,8,0,5,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237643 : Forces 13 101 12 [2,1,11,0,8,0,5,9,0,7,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step333056 : Forces 13 101 13 [2,1,0,11,8,0,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333057 : Forces 13 101 13 [2,1,12,11,8,0,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333058 : Forces 13 101 13 [2,1,0,11,8,12,5,9,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step333059 : Forces 13 101 13 [2,1,0,11,8,0,5,9,12,7,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step237644 : Forces 13 101 12 [2,1,0,11,8,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step333056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333057⟩, True.intro⟩, True.intro⟩, step333058⟩, True.intro⟩, True.intro⟩, step333059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333060 : Forces 13 101 13 [2,1,0,0,8,11,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step333061 : Forces 13 101 13 [2,1,12,0,8,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443249 : Forces 13 101 16 [2,1,0,12,8,11,5,9,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443250 : Forces 13 101 16 [2,1,15,12,8,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step443251 : Forces 13 101 16 [2,1,0,12,8,11,5,9,15,7,6,4] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step429048 : Forces 13 101 15 [2,1,0,12,8,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step443249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395889 : Forces 13 101 14 [2,1,0,12,8,11,5,9,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step429048
  decide +kernel

theorem step333062 : Forces 13 101 13 [2,1,0,12,8,11,5,9,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395889
  decide +kernel

theorem step333063 : Forces 13 101 13 [2,1,0,0,8,11,5,9,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step237645 : Forces 13 101 12 [2,1,0,0,8,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step333060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333061⟩, step333062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237646 : Forces 13 101 12 [2,1,0,0,8,0,5,9,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155705 : Forces 13 101 11 [2,1,0,0,8,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step237642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237643⟩, step237644⟩, True.intro⟩, step237645⟩, True.intro⟩, True.intro⟩, step237646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92565 : Forces 13 101 10 [2,1,0,0,8,0,5,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155705
  decide +kernel

theorem step237647 : Forces 13 101 12 [2,1,0,0,8,0,5,0,9,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step237648 : Forces 13 101 12 [2,1,11,0,8,0,5,0,9,7,6,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step333064 : Forces 13 101 13 [2,1,0,11,8,0,5,0,9,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step333065 : Forces 13 101 13 [2,1,12,11,8,0,5,0,9,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333066 : Forces 13 101 13 [2,1,0,11,8,12,5,0,9,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step333067 : Forces 13 101 13 [2,1,0,11,8,0,5,12,9,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step237649 : Forces 13 101 12 [2,1,0,11,8,0,5,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step333064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333065⟩, True.intro⟩, True.intro⟩, step333066⟩, True.intro⟩, step333067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237650 : Forces 13 101 12 [2,1,0,0,8,11,5,0,9,7,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step237651 : Forces 13 101 12 [2,1,0,0,8,0,5,11,9,7,6,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step155706 : Forces 13 101 11 [2,1,0,0,8,0,5,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step237647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237648⟩, step237649⟩, True.intro⟩, step237650⟩, True.intro⟩, step237651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92566 : Forces 13 101 10 [2,1,0,0,8,0,5,0,9,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155706
  decide +kernel

theorem step44895 : Forces 13 101 9 [2,1,0,0,8,0,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step92561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92562⟩, step92563⟩, True.intro⟩, step92564⟩, True.intro⟩, step92565⟩, step92566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44896 : Forces 13 101 9 [2,1,0,0,0,8,5,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step44897 : Forces 13 101 9 [2,1,0,0,0,0,5,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step44898 : Forces 13 101 9 [2,1,0,0,0,0,5,0,8,7,6,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step19903 : Forces 13 101 8 [2,1,0,0,0,0,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step44892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44893⟩, step44894⟩, step44895⟩, step44896⟩, True.intro⟩, step44897⟩, step44898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9011 : Forces 13 101 7 [2,1,0,0,0,0,0,5,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step9012 : Forces 13 101 7 [2,1,6,0,0,0,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(385,p 0x1965931282a9a268c41862083102),(384,p 0x196592d282a9a268a41852082902),(385,p 0x6572529226962108),(1154,p 0x6552529226962108),(384,p 0x195494a46962108)] ?_
  decide +kernel

end Pure13L101
