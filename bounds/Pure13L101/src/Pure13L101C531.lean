import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62659 : Forces 13 101 10 [1,3,0,0,0,7,5,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step62660 : Forces 13 101 10 [1,3,9,0,0,7,5,0,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step115600 : Forces 13 101 11 [1,3,0,9,0,7,5,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step115601 : Forces 13 101 11 [1,3,10,9,0,7,5,0,0,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step115602 : Forces 13 101 11 [1,3,0,9,10,7,5,0,0,0,2,6] [] Required := by
  refine priced 9995 [(123,p 0x1965931071683094144a083c718838c2),(618,p 0xcb29928388418420a24418820c2),(123,p 0x6594c941c420c24418820c2),(617,p 0x6574c941c420c24418820c2),(371,p 0xba64210)] ?_
  decide +kernel

theorem step183644 : Forces 13 101 12 [1,3,0,9,0,7,5,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183645 : Forces 13 101 12 [1,3,11,9,0,7,5,10,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183646 : Forces 13 101 12 [1,3,0,9,11,7,5,10,0,0,2,6] [] Required := by
  refine priced 10002 [(556,p 0x32c92940949c4a4c24418820c2),(1111,p 0x195c94a04a4e24418820c2),(555,p 0x2e4a52)] ?_
  decide +kernel

theorem step183647 : Forces 13 101 12 [1,3,0,9,0,7,5,10,11,0,2,6] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step183648 : Forces 13 101 12 [1,3,0,9,0,7,5,10,0,11,2,6] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step115603 : Forces 13 101 11 [1,3,0,9,0,7,5,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183645⟩, True.intro⟩, step183646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183647⟩, step183648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115604 : Forces 13 101 11 [1,3,0,9,0,7,5,0,10,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step115605 : Forces 13 101 11 [1,3,0,9,0,7,5,0,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62661 : Forces 13 101 10 [1,3,0,9,0,7,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115601⟩, True.intro⟩, step115602⟩, True.intro⟩, True.intro⟩, step115603⟩, step115604⟩, step115605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115606 : Forces 13 101 11 [1,3,0,0,9,7,5,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step115607 : Forces 13 101 11 [1,3,10,0,9,7,5,0,0,0,2,6] [] Required := by
  refine priced 10002 [(435,p 0x195d3250710830841478a41852082902),(1739,p 0x5d344841c2108),(2174,p 0x174c84202108),(1739,p 0x4c84202108)] ?_
  decide +kernel

theorem step115608 : Forces 13 101 11 [1,3,0,10,9,7,5,0,0,0,2,6] [] Required := by
  refine priced 6 [(1,p 0xcb29928388418420a24418820c2)] ?_
  decide +kernel

theorem step115609 : Forces 13 101 11 [1,3,0,0,9,7,5,10,0,0,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step183649 : Forces 13 101 12 [1,3,0,0,9,7,5,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183650 : Forces 13 101 12 [1,3,11,0,9,7,5,0,10,0,2,6] [] Required := by
  refine priced 5000 [(238,p 0xc98a493250712830841478e41852082902),(238,p 0x18a5112107162106),(1429,p 0x5a9444841c2108)] ?_
  decide +kernel

theorem step359403 : Forces 13 101 14 [1,3,0,11,9,7,5,0,10,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step359404 : Forces 13 101 14 [1,3,13,11,9,7,5,0,10,0,2,6] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step359405 : Forces 13 101 14 [1,3,0,11,9,7,5,13,10,0,2,6] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step359406 : Forces 13 101 14 [1,3,0,11,9,7,5,0,10,13,2,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step271415 : Forces 13 101 13 [1,3,0,11,9,7,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step359403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359405⟩, True.intro⟩, step359406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183651 : Forces 13 101 12 [1,3,0,11,9,7,5,0,10,0,2,6] [] Required := by
  refine advance 5 7 ?_ step271415
  decide +kernel

theorem step183652 : Forces 13 101 12 [1,3,0,0,9,7,5,11,10,0,2,6] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step183653 : Forces 13 101 12 [1,3,0,0,9,7,5,0,10,11,2,6] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step115610 : Forces 13 101 11 [1,3,0,0,9,7,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183650⟩, step183651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183652⟩, True.intro⟩, step183653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115611 : Forces 13 101 11 [1,3,0,0,9,7,5,0,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62662 : Forces 13 101 10 [1,3,0,0,9,7,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115607⟩, step115608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115609⟩, step115610⟩, step115611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115612 : Forces 13 101 11 [1,3,0,0,0,7,5,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step115613 : Forces 13 101 11 [1,3,10,0,0,7,5,9,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step183654 : Forces 13 101 12 [1,3,0,10,0,7,5,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183655 : Forces 13 101 12 [1,3,11,10,0,7,5,9,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step183656 : Forces 13 101 12 [1,3,0,10,11,7,5,9,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step183657 : Forces 13 101 12 [1,3,0,10,0,7,5,9,11,0,2,6] [] Required := by
  refine priced 10003 [(556,p 0x3262922d4822394824418820c2),(1111,p 0x192d491e314824418820c2),(555,p 0x294a)] ?_
  decide +kernel

theorem step183658 : Forces 13 101 12 [1,3,0,10,0,7,5,9,0,11,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step115614 : Forces 13 101 11 [1,3,0,10,0,7,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183655⟩, True.intro⟩, step183656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183657⟩, step183658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115615 : Forces 13 101 11 [1,3,0,0,10,7,5,9,0,0,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step115616 : Forces 13 101 11 [1,3,0,0,0,7,5,9,10,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x64c5245a9044f24418820c2),(256,p 0x32629244d24418820c2),(513,p 0x325a9244d24418820c2),(256,p 0x325a923cd24418820c2),(257,p 0x5a943491c318818c2)] ?_
  decide +kernel

theorem step115617 : Forces 13 101 11 [1,3,0,0,0,7,5,9,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62663 : Forces 13 101 10 [1,3,0,0,0,7,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115613⟩, step115614⟩, step115615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115616⟩, step115617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115618 : Forces 13 101 11 [1,3,0,0,0,7,5,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step115619 : Forces 13 101 11 [1,3,10,0,0,7,5,0,9,0,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e68841842082102),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step115620 : Forces 13 101 11 [1,3,0,10,0,7,5,0,9,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step183659 : Forces 13 101 12 [1,3,0,0,10,7,5,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183660 : Forces 13 101 12 [1,3,11,0,10,7,5,0,9,0,2,6] [] Required := by
  refine priced 10002 [(1429,p 0x64b524992838841868841842082102),(1428,p 0x5a9444841c2108)] ?_
  decide +kernel

theorem step359407 : Forces 13 101 14 [1,3,0,11,10,7,5,0,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step359408 : Forces 13 101 14 [1,3,13,11,10,7,5,0,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step359409 : Forces 13 101 14 [1,3,0,11,10,7,5,13,9,0,2,6] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step359410 : Forces 13 101 14 [1,3,0,11,10,7,5,0,9,13,2,6] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step271416 : Forces 13 101 13 [1,3,0,11,10,7,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step359407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359409⟩, True.intro⟩, step359410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183661 : Forces 13 101 12 [1,3,0,11,10,7,5,0,9,0,2,6] [] Required := by
  refine advance 5 7 ?_ step271416
  decide +kernel

theorem step359411 : Forces 13 101 14 [1,3,0,0,10,7,5,11,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359412 : Forces 13 101 14 [1,3,13,0,10,7,5,11,9,0,2,6] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step359413 : Forces 13 101 14 [1,3,0,13,10,7,5,11,9,0,2,6] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step359414 : Forces 13 101 14 [1,3,0,0,10,7,5,11,9,13,2,6] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step271417 : Forces 13 101 13 [1,3,0,0,10,7,5,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step359411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359412⟩, step359413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183662 : Forces 13 101 12 [1,3,0,0,10,7,5,11,9,0,2,6] [] Required := by
  refine advance 5 7 ?_ step271417
  decide +kernel

theorem step183663 : Forces 13 101 12 [1,3,0,0,10,7,5,0,9,11,2,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step115621 : Forces 13 101 11 [1,3,0,0,10,7,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183660⟩, step183661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183662⟩, True.intro⟩, step183663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115622 : Forces 13 101 11 [1,3,0,0,0,7,5,10,9,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x64c5245a9044f24418820c2),(256,p 0x32629244d24418820c2),(513,p 0x325a9244d24418820c2),(256,p 0x325a923cd24418820c2),(257,p 0x5a943491c318818c2)] ?_
  decide +kernel

theorem step115623 : Forces 13 101 11 [1,3,0,0,0,7,5,0,9,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62664 : Forces 13 101 10 [1,3,0,0,0,7,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115619⟩, step115620⟩, step115621⟩, True.intro⟩, True.intro⟩, step115622⟩, True.intro⟩, step115623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62665 : Forces 13 101 10 [1,3,0,0,0,7,5,0,0,9,2,6] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a2420e3491c318818c2),(2,p 0x132108162108)] ?_
  decide +kernel

theorem step29454 : Forces 13 101 9 [1,3,0,0,0,7,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62660⟩, step62661⟩, step62662⟩, True.intro⟩, True.intro⟩, step62663⟩, step62664⟩, step62665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13552 : Forces 13 101 8 [1,3,0,0,0,7,5,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29454
  decide +kernel

theorem step62666 : Forces 13 101 10 [1,3,0,0,0,0,5,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step62667 : Forces 13 101 10 [1,3,9,0,0,0,5,7,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step115624 : Forces 13 101 11 [1,3,0,9,0,0,5,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step115625 : Forces 13 101 11 [1,3,10,9,0,0,5,7,0,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step183664 : Forces 13 101 12 [1,3,0,9,10,0,5,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183665 : Forces 13 101 12 [1,3,11,9,10,0,5,7,0,0,2,6] [] Required := by
  refine priced 10002 [(345,p 0x1964c4a05a4e4c83143188),(1724,p 0xca64a50252722318a),(345,p 0x194c94a0318c)] ?_
  decide +kernel

theorem step359415 : Forces 13 101 14 [1,3,0,9,10,11,5,7,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359416 : Forces 13 101 14 [1,3,13,9,10,11,5,7,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step359417 : Forces 13 101 14 [1,3,0,9,10,11,5,7,13,0,2,6] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step359418 : Forces 13 101 14 [1,3,0,9,10,11,5,7,0,13,2,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step271418 : Forces 13 101 13 [1,3,0,9,10,11,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step359415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359417⟩, step359418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183666 : Forces 13 101 12 [1,3,0,9,10,11,5,7,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271418
  decide +kernel

theorem step183667 : Forces 13 101 12 [1,3,0,9,10,0,5,7,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step183668 : Forces 13 101 12 [1,3,0,9,10,0,5,7,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115626 : Forces 13 101 11 [1,3,0,9,10,0,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183665⟩, True.intro⟩, True.intro⟩, step183666⟩, True.intro⟩, True.intro⟩, step183667⟩, step183668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183669 : Forces 13 101 12 [1,3,0,9,0,10,5,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183670 : Forces 13 101 12 [1,3,11,9,0,10,5,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step359419 : Forces 13 101 14 [1,3,0,9,11,10,5,7,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359420 : Forces 13 101 14 [1,3,13,9,11,10,5,7,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step359421 : Forces 13 101 14 [1,3,0,9,11,10,5,7,13,0,2,6] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step359422 : Forces 13 101 14 [1,3,0,9,11,10,5,7,0,13,2,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step271419 : Forces 13 101 13 [1,3,0,9,11,10,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step359419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359421⟩, step359422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183671 : Forces 13 101 12 [1,3,0,9,11,10,5,7,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271419
  decide +kernel

theorem step359423 : Forces 13 101 14 [1,3,0,9,0,10,5,7,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step359424 : Forces 13 101 14 [1,3,13,9,0,10,5,7,11,0,2,6] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step359425 : Forces 13 101 14 [1,3,0,9,13,10,5,7,11,0,2,6] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step359426 : Forces 13 101 14 [1,3,0,9,0,10,5,7,11,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271420 : Forces 13 101 13 [1,3,0,9,0,10,5,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step359423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359424⟩, True.intro⟩, step359425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183672 : Forces 13 101 12 [1,3,0,9,0,10,5,7,11,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271420
  decide +kernel

theorem step183673 : Forces 13 101 12 [1,3,0,9,0,10,5,7,0,11,2,6] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step115627 : Forces 13 101 11 [1,3,0,9,0,10,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183670⟩, True.intro⟩, step183671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183672⟩, step183673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183674 : Forces 13 101 12 [1,3,0,9,0,0,5,7,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step183675 : Forces 13 101 12 [1,3,11,9,0,0,5,7,10,0,2,6] [] Required := by
  refine priced 10002 [(345,p 0xc98a48c5205a8e4d118a40a51852882942),(1724,p 0xc52889a2948),(345,p 0xc5286962948)] ?_
  decide +kernel

theorem step183676 : Forces 13 101 12 [1,3,0,9,11,0,5,7,10,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step359427 : Forces 13 101 14 [1,3,0,9,0,11,5,7,10,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step359428 : Forces 13 101 14 [1,3,13,9,0,11,5,7,10,0,2,6] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step359429 : Forces 13 101 14 [1,3,0,9,13,11,5,7,10,0,2,6] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step359430 : Forces 13 101 14 [1,3,0,9,0,11,5,7,10,13,2,6] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step271421 : Forces 13 101 13 [1,3,0,9,0,11,5,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step359427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359428⟩, True.intro⟩, step359429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183677 : Forces 13 101 12 [1,3,0,9,0,11,5,7,10,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271421
  decide +kernel

theorem step183678 : Forces 13 101 12 [1,3,0,9,0,0,5,7,10,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step115628 : Forces 13 101 11 [1,3,0,9,0,0,5,7,10,0,2,6] [] Required := by
  refine splitGap ?_ step183674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183675⟩, True.intro⟩, step183676⟩, step183677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115629 : Forces 13 101 11 [1,3,0,9,0,0,5,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step62668 : Forces 13 101 10 [1,3,0,9,0,0,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115625⟩, True.intro⟩, step115626⟩, step115627⟩, True.intro⟩, True.intro⟩, step115628⟩, step115629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115630 : Forces 13 101 11 [1,3,0,0,9,0,5,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115631 : Forces 13 101 11 [1,3,10,0,9,0,5,7,0,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb9294863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step183679 : Forces 13 101 12 [1,3,0,10,9,0,5,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183680 : Forces 13 101 12 [1,3,11,10,9,0,5,7,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271e318a)] ?_
  decide +kernel

theorem step359431 : Forces 13 101 14 [1,3,0,10,9,11,5,7,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359432 : Forces 13 101 14 [1,3,13,10,9,11,5,7,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step359433 : Forces 13 101 14 [1,3,0,10,9,11,5,7,13,0,2,6] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step409301 : Forces 13 101 15 [1,3,0,10,9,11,5,7,0,13,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409302 : Forces 13 101 15 [1,3,14,10,9,11,5,7,0,13,2,6] [] Required := by
  refine priced 4 [(1,p 0x2a4a50),(1,p 0x4a52)] ?_
  decide +kernel

theorem step409303 : Forces 13 101 15 [1,3,0,10,9,11,5,7,14,13,2,6] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step359434 : Forces 13 101 14 [1,3,0,10,9,11,5,7,0,13,2,6] [] Required := by
  refine splitGap ?_ step409301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271422 : Forces 13 101 13 [1,3,0,10,9,11,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step359431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359433⟩, step359434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183681 : Forces 13 101 12 [1,3,0,10,9,11,5,7,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271422
  decide +kernel

theorem step183682 : Forces 13 101 12 [1,3,0,10,9,0,5,7,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step183683 : Forces 13 101 12 [1,3,0,10,9,0,5,7,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115632 : Forces 13 101 11 [1,3,0,10,9,0,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183680⟩, True.intro⟩, True.intro⟩, step183681⟩, True.intro⟩, True.intro⟩, step183682⟩, step183683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183684 : Forces 13 101 12 [1,3,0,0,9,10,5,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183685 : Forces 13 101 12 [1,3,11,0,9,10,5,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step359435 : Forces 13 101 14 [1,3,0,11,9,10,5,7,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359436 : Forces 13 101 14 [1,3,13,11,9,10,5,7,0,0,2,6] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step359437 : Forces 13 101 14 [1,3,0,11,9,10,5,7,13,0,2,6] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step359438 : Forces 13 101 14 [1,3,0,11,9,10,5,7,0,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271423 : Forces 13 101 13 [1,3,0,11,9,10,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step359435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359437⟩, step359438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183686 : Forces 13 101 12 [1,3,0,11,9,10,5,7,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271423
  decide +kernel

theorem step183687 : Forces 13 101 12 [1,3,0,0,9,10,5,7,11,0,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x18a50b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step183688 : Forces 13 101 12 [1,3,0,0,9,10,5,7,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115633 : Forces 13 101 11 [1,3,0,0,9,10,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183685⟩, step183686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183687⟩, step183688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115634 : Forces 13 101 11 [1,3,0,0,9,0,5,7,10,0,2,6] [] Required := by
  refine priced 9999 [(794,p 0x19314918a40b51c992628f2c518828c2),(158,p 0xc98a48b520990628f2c518828c2),(159,p 0xe63091c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step115635 : Forces 13 101 11 [1,3,0,0,9,0,5,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step62669 : Forces 13 101 10 [1,3,0,0,9,0,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115631⟩, step115632⟩, True.intro⟩, step115633⟩, True.intro⟩, True.intro⟩, step115634⟩, step115635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115636 : Forces 13 101 11 [1,3,0,0,0,9,5,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step115637 : Forces 13 101 11 [1,3,10,0,0,9,5,7,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step183689 : Forces 13 101 12 [1,3,0,10,0,9,5,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183690 : Forces 13 101 12 [1,3,11,10,0,9,5,7,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step183691 : Forces 13 101 12 [1,3,0,10,11,9,5,7,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step359439 : Forces 13 101 14 [1,3,0,10,0,9,5,7,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step359440 : Forces 13 101 14 [1,3,13,10,0,9,5,7,11,0,2,6] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step359441 : Forces 13 101 14 [1,3,0,10,13,9,5,7,11,0,2,6] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step359442 : Forces 13 101 14 [1,3,0,10,0,9,5,7,11,13,2,6] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step271424 : Forces 13 101 13 [1,3,0,10,0,9,5,7,11,0,2,6] [] Required := by
  refine splitGap ?_ step359439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359440⟩, True.intro⟩, step359441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183692 : Forces 13 101 12 [1,3,0,10,0,9,5,7,11,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271424
  decide +kernel

theorem step183693 : Forces 13 101 12 [1,3,0,10,0,9,5,7,0,11,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step115638 : Forces 13 101 11 [1,3,0,10,0,9,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183690⟩, True.intro⟩, step183691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183692⟩, step183693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183694 : Forces 13 101 12 [1,3,0,0,10,9,5,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183695 : Forces 13 101 12 [1,3,11,0,10,9,5,7,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step183696 : Forces 13 101 12 [1,3,0,11,10,9,5,7,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step183697 : Forces 13 101 12 [1,3,0,0,10,9,5,7,11,0,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x18a50b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step183698 : Forces 13 101 12 [1,3,0,0,10,9,5,7,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115639 : Forces 13 101 11 [1,3,0,0,10,9,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step183694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183695⟩, step183696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183697⟩, step183698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115640 : Forces 13 101 11 [1,3,0,0,0,9,5,7,10,0,2,6] [] Required := by
  refine priced 10000 [(545,p 0xc98a48c5205a8e4d12c518828c2),(728,p 0x325a923cb24418820c2),(182,p 0x5a943491c318818c2),(181,p 0x59218c6)] ?_
  decide +kernel

theorem step115641 : Forces 13 101 11 [1,3,0,0,0,9,5,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step62670 : Forces 13 101 10 [1,3,0,0,0,9,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step115636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115637⟩, step115638⟩, step115639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115640⟩, step115641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62671 : Forces 13 101 10 [1,3,0,0,0,0,5,7,9,0,2,6] [] Required := by
  refine priced 9999 [(204,p 0x326292314816a3934d12c518828c2),(612,p 0x326292314816a39344f2c518828c2),(204,p 0xc96a4933cb24418820c2),(409,p 0xf2c91c318818c2),(204,p 0x1a59218c6)] ?_
  decide +kernel

theorem step62672 : Forces 13 101 10 [1,3,0,0,0,0,5,7,0,9,2,6] [] Required := by
  refine priced 1 [(1,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step29455 : Forces 13 101 9 [1,3,0,0,0,0,5,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step62666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62667⟩, step62668⟩, step62669⟩, step62670⟩, True.intro⟩, True.intro⟩, step62671⟩, step62672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13553 : Forces 13 101 8 [1,3,0,0,0,0,5,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29455
  decide +kernel

end Pure13L101
