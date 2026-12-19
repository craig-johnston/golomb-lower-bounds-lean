import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96384 : Forces 13 101 10 [3,1,0,0,0,0,0,7,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step96385 : Forces 13 101 10 [3,1,9,0,0,0,0,7,5,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482699e68a41852082902),(1177,p 0x192949226962108),(3529,p 0x1e6962108)] ?_
  decide +kernel

theorem step161329 : Forces 13 101 11 [3,1,0,9,0,0,0,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step161330 : Forces 13 101 11 [3,1,10,9,0,0,0,7,5,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a41344d18a40a51852882942),(1818,p 0xa52889a294a),(1818,p 0x79a294a),(1819,p 0x318c)] ?_
  decide +kernel

theorem step246445 : Forces 13 101 12 [3,1,0,9,10,0,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246446 : Forces 13 101 12 [3,1,11,9,10,0,0,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400617 : Forces 13 101 14 [3,1,0,9,10,11,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400618 : Forces 13 101 14 [3,1,13,9,10,11,0,7,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step430828 : Forces 13 101 15 [3,1,0,9,10,11,13,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430829 : Forces 13 101 15 [3,1,14,9,10,11,13,7,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step430830 : Forces 13 101 15 [3,1,0,9,10,11,13,7,5,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step400619 : Forces 13 101 14 [3,1,0,9,10,11,13,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400620 : Forces 13 101 14 [3,1,0,9,10,11,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step342651 : Forces 13 101 13 [3,1,0,9,10,11,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400619⟩, True.intro⟩, True.intro⟩, step400620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246447 : Forces 13 101 12 [3,1,0,9,10,11,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342651
  decide +kernel

theorem step400621 : Forces 13 101 14 [3,1,0,9,10,0,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400622 : Forces 13 101 14 [3,1,13,9,10,0,11,7,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step400623 : Forces 13 101 14 [3,1,0,9,10,13,11,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step400624 : Forces 13 101 14 [3,1,0,9,10,0,11,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step342652 : Forces 13 101 13 [3,1,0,9,10,0,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400622⟩, True.intro⟩, True.intro⟩, step400623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246448 : Forces 13 101 12 [3,1,0,9,10,0,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342652
  decide +kernel

theorem step246449 : Forces 13 101 12 [3,1,0,9,10,0,0,7,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step161331 : Forces 13 101 11 [3,1,0,9,10,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246446⟩, True.intro⟩, True.intro⟩, step246447⟩, step246448⟩, True.intro⟩, True.intro⟩, step246449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246450 : Forces 13 101 12 [3,1,0,9,0,10,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246451 : Forces 13 101 12 [3,1,11,9,0,10,0,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400625 : Forces 13 101 14 [3,1,0,9,11,10,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400626 : Forces 13 101 14 [3,1,13,9,11,10,0,7,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step400627 : Forces 13 101 14 [3,1,0,9,11,10,13,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step400628 : Forces 13 101 14 [3,1,0,9,11,10,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step342653 : Forces 13 101 13 [3,1,0,9,11,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400627⟩, True.intro⟩, True.intro⟩, step400628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246452 : Forces 13 101 12 [3,1,0,9,11,10,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342653
  decide +kernel

theorem step400629 : Forces 13 101 14 [3,1,0,9,0,10,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400630 : Forces 13 101 14 [3,1,13,9,0,10,11,7,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step400631 : Forces 13 101 14 [3,1,0,9,13,10,11,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step400632 : Forces 13 101 14 [3,1,0,9,0,10,11,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342654 : Forces 13 101 13 [3,1,0,9,0,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400630⟩, True.intro⟩, step400631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246453 : Forces 13 101 12 [3,1,0,9,0,10,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342654
  decide +kernel

theorem step246454 : Forces 13 101 12 [3,1,0,9,0,10,0,7,5,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161332 : Forces 13 101 11 [3,1,0,9,0,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246451⟩, True.intro⟩, step246452⟩, True.intro⟩, step246453⟩, True.intro⟩, True.intro⟩, step246454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246455 : Forces 13 101 12 [3,1,0,9,0,0,10,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246456 : Forces 13 101 12 [3,1,11,9,0,0,10,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400633 : Forces 13 101 14 [3,1,0,9,11,0,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400634 : Forces 13 101 14 [3,1,13,9,11,0,10,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step430831 : Forces 13 101 15 [3,1,0,9,11,13,10,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430832 : Forces 13 101 15 [3,1,14,9,11,13,10,7,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step430833 : Forces 13 101 15 [3,1,0,9,11,13,10,7,5,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step400635 : Forces 13 101 14 [3,1,0,9,11,13,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400636 : Forces 13 101 14 [3,1,0,9,11,0,10,7,5,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step342655 : Forces 13 101 13 [3,1,0,9,11,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400634⟩, True.intro⟩, True.intro⟩, step400635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246457 : Forces 13 101 12 [3,1,0,9,11,0,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342655
  decide +kernel

theorem step400637 : Forces 13 101 14 [3,1,0,9,0,11,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400638 : Forces 13 101 14 [3,1,13,9,0,11,10,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step400639 : Forces 13 101 14 [3,1,0,9,13,11,10,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step400640 : Forces 13 101 14 [3,1,0,9,0,11,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342656 : Forces 13 101 13 [3,1,0,9,0,11,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400638⟩, True.intro⟩, step400639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246458 : Forces 13 101 12 [3,1,0,9,0,11,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342656
  decide +kernel

theorem step246459 : Forces 13 101 12 [3,1,0,9,0,0,10,7,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step161333 : Forces 13 101 11 [3,1,0,9,0,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246456⟩, True.intro⟩, step246457⟩, step246458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161334 : Forces 13 101 11 [3,1,0,9,0,0,0,7,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96386 : Forces 13 101 10 [3,1,0,9,0,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step161329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161330⟩, True.intro⟩, step161331⟩, step161332⟩, step161333⟩, True.intro⟩, True.intro⟩, step161334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161335 : Forces 13 101 11 [3,1,0,0,9,0,0,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step161336 : Forces 13 101 11 [3,1,10,0,9,0,0,7,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c831468a41852082902),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step246460 : Forces 13 101 12 [3,1,0,10,9,0,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246461 : Forces 13 101 12 [3,1,11,10,9,0,0,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400641 : Forces 13 101 14 [3,1,0,10,9,11,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400642 : Forces 13 101 14 [3,1,13,10,9,11,0,7,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step400643 : Forces 13 101 14 [3,1,0,10,9,11,13,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step400644 : Forces 13 101 14 [3,1,0,10,9,11,0,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step342657 : Forces 13 101 13 [3,1,0,10,9,11,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400643⟩, True.intro⟩, True.intro⟩, step400644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246462 : Forces 13 101 12 [3,1,0,10,9,11,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342657
  decide +kernel

theorem step400645 : Forces 13 101 14 [3,1,0,10,9,0,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400646 : Forces 13 101 14 [3,1,13,10,9,0,11,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step430834 : Forces 13 101 15 [3,1,0,10,9,13,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430835 : Forces 13 101 15 [3,1,14,10,9,13,11,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step430836 : Forces 13 101 15 [3,1,0,10,9,13,11,7,5,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step400647 : Forces 13 101 14 [3,1,0,10,9,13,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400648 : Forces 13 101 14 [3,1,0,10,9,0,11,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step342658 : Forces 13 101 13 [3,1,0,10,9,0,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400646⟩, True.intro⟩, True.intro⟩, step400647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246463 : Forces 13 101 12 [3,1,0,10,9,0,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342658
  decide +kernel

theorem step246464 : Forces 13 101 12 [3,1,0,10,9,0,0,7,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step161337 : Forces 13 101 11 [3,1,0,10,9,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246461⟩, True.intro⟩, True.intro⟩, step246462⟩, step246463⟩, True.intro⟩, True.intro⟩, step246464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246465 : Forces 13 101 12 [3,1,0,0,9,10,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246466 : Forces 13 101 12 [3,1,11,0,9,10,0,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400649 : Forces 13 101 14 [3,1,0,11,9,10,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400650 : Forces 13 101 14 [3,1,13,11,9,10,0,7,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step400651 : Forces 13 101 14 [3,1,0,11,9,10,13,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step400652 : Forces 13 101 14 [3,1,0,11,9,10,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step342659 : Forces 13 101 13 [3,1,0,11,9,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400651⟩, True.intro⟩, True.intro⟩, step400652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246467 : Forces 13 101 12 [3,1,0,11,9,10,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342659
  decide +kernel

theorem step400653 : Forces 13 101 14 [3,1,0,0,9,10,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443883 : Forces 13 101 16 [3,1,13,0,9,10,11,7,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443884 : Forces 13 101 16 [3,1,13,15,9,10,11,7,5,0,6,2] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step443885 : Forces 13 101 16 [3,1,13,0,9,10,11,7,5,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step430837 : Forces 13 101 15 [3,1,13,0,9,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step443883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400654 : Forces 13 101 14 [3,1,13,0,9,10,11,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430837
  decide +kernel

theorem step430838 : Forces 13 101 15 [3,1,0,13,9,10,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430839 : Forces 13 101 15 [3,1,14,13,9,10,11,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step430840 : Forces 13 101 15 [3,1,0,13,9,10,11,7,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step400655 : Forces 13 101 14 [3,1,0,13,9,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400656 : Forces 13 101 14 [3,1,0,0,9,10,11,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342660 : Forces 13 101 13 [3,1,0,0,9,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400654⟩, step400655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246468 : Forces 13 101 12 [3,1,0,0,9,10,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342660
  decide +kernel

theorem step246469 : Forces 13 101 12 [3,1,0,0,9,10,0,7,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step161338 : Forces 13 101 11 [3,1,0,0,9,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246466⟩, step246467⟩, True.intro⟩, True.intro⟩, step246468⟩, True.intro⟩, True.intro⟩, step246469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246470 : Forces 13 101 12 [3,1,0,0,9,0,10,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step246471 : Forces 13 101 12 [3,1,11,0,9,0,10,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400657 : Forces 13 101 14 [3,1,0,11,9,0,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400658 : Forces 13 101 14 [3,1,13,11,9,0,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step400659 : Forces 13 101 14 [3,1,0,11,9,13,10,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step400660 : Forces 13 101 14 [3,1,0,11,9,0,10,7,5,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step342661 : Forces 13 101 13 [3,1,0,11,9,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400658⟩, True.intro⟩, True.intro⟩, step400659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246472 : Forces 13 101 12 [3,1,0,11,9,0,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342661
  decide +kernel

theorem step400661 : Forces 13 101 14 [3,1,0,0,9,11,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step400662 : Forces 13 101 14 [3,1,13,0,9,11,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step400663 : Forces 13 101 14 [3,1,0,13,9,11,10,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step400664 : Forces 13 101 14 [3,1,0,0,9,11,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342662 : Forces 13 101 13 [3,1,0,0,9,11,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400662⟩, step400663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246473 : Forces 13 101 12 [3,1,0,0,9,11,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342662
  decide +kernel

theorem step246474 : Forces 13 101 12 [3,1,0,0,9,0,10,7,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step161339 : Forces 13 101 11 [3,1,0,0,9,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246471⟩, step246472⟩, True.intro⟩, step246473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161340 : Forces 13 101 11 [3,1,0,0,9,0,0,7,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96387 : Forces 13 101 10 [3,1,0,0,9,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step161335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161336⟩, step161337⟩, True.intro⟩, step161338⟩, step161339⟩, True.intro⟩, True.intro⟩, step161340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161341 : Forces 13 101 11 [3,1,0,0,0,9,0,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161342 : Forces 13 101 11 [3,1,10,0,0,9,0,7,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e61e68a41852082102),(555,p 0x19314914a41324e61e68841842082102),(1111,p 0x52941ce71a2108),(1111,p 0x1ce7162108)] ?_
  decide +kernel

theorem step246475 : Forces 13 101 12 [3,1,0,10,0,9,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246476 : Forces 13 101 12 [3,1,11,10,0,9,0,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400665 : Forces 13 101 14 [3,1,0,10,11,9,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400666 : Forces 13 101 14 [3,1,13,10,11,9,0,7,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step400667 : Forces 13 101 14 [3,1,0,10,11,9,13,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step400668 : Forces 13 101 14 [3,1,0,10,11,9,0,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342663 : Forces 13 101 13 [3,1,0,10,11,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400667⟩, True.intro⟩, True.intro⟩, step400668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246477 : Forces 13 101 12 [3,1,0,10,11,9,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342663
  decide +kernel

theorem step400669 : Forces 13 101 14 [3,1,0,10,0,9,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400670 : Forces 13 101 14 [3,1,13,10,0,9,11,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step400671 : Forces 13 101 14 [3,1,0,10,13,9,11,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step400672 : Forces 13 101 14 [3,1,0,10,0,9,11,7,5,13,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342664 : Forces 13 101 13 [3,1,0,10,0,9,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400670⟩, True.intro⟩, step400671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246478 : Forces 13 101 12 [3,1,0,10,0,9,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342664
  decide +kernel

theorem step246479 : Forces 13 101 12 [3,1,0,10,0,9,0,7,5,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161343 : Forces 13 101 11 [3,1,0,10,0,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246476⟩, True.intro⟩, step246477⟩, True.intro⟩, step246478⟩, True.intro⟩, True.intro⟩, step246479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246480 : Forces 13 101 12 [3,1,0,0,10,9,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246481 : Forces 13 101 12 [3,1,11,0,10,9,0,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400673 : Forces 13 101 14 [3,1,0,11,10,9,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step443886 : Forces 13 101 16 [3,1,13,11,10,9,0,7,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443887 : Forces 13 101 16 [3,1,13,11,10,9,15,7,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step443888 : Forces 13 101 16 [3,1,13,11,10,9,0,7,5,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step430841 : Forces 13 101 15 [3,1,13,11,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step443886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443887⟩, True.intro⟩, True.intro⟩, step443888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400674 : Forces 13 101 14 [3,1,13,11,10,9,0,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430841
  decide +kernel

theorem step430842 : Forces 13 101 15 [3,1,0,11,10,9,13,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430843 : Forces 13 101 15 [3,1,14,11,10,9,13,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step430844 : Forces 13 101 15 [3,1,0,11,10,9,13,7,5,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step400675 : Forces 13 101 14 [3,1,0,11,10,9,13,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400676 : Forces 13 101 14 [3,1,0,11,10,9,0,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342665 : Forces 13 101 13 [3,1,0,11,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400675⟩, True.intro⟩, True.intro⟩, step400676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246482 : Forces 13 101 12 [3,1,0,11,10,9,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342665
  decide +kernel

theorem step400677 : Forces 13 101 14 [3,1,0,0,10,9,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443889 : Forces 13 101 16 [3,1,13,0,10,9,11,7,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443890 : Forces 13 101 16 [3,1,13,15,10,9,11,7,5,0,6,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step443891 : Forces 13 101 16 [3,1,13,0,10,9,11,7,5,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step430845 : Forces 13 101 15 [3,1,13,0,10,9,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step443889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400678 : Forces 13 101 14 [3,1,13,0,10,9,11,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step430845
  decide +kernel

theorem step400679 : Forces 13 101 14 [3,1,0,13,10,9,11,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step400680 : Forces 13 101 14 [3,1,0,0,10,9,11,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step342666 : Forces 13 101 13 [3,1,0,0,10,9,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400678⟩, step400679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246483 : Forces 13 101 12 [3,1,0,0,10,9,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342666
  decide +kernel

theorem step246484 : Forces 13 101 12 [3,1,0,0,10,9,0,7,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step161344 : Forces 13 101 11 [3,1,0,0,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246481⟩, step246482⟩, True.intro⟩, True.intro⟩, step246483⟩, True.intro⟩, True.intro⟩, step246484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246485 : Forces 13 101 12 [3,1,0,0,0,9,10,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246486 : Forces 13 101 12 [3,1,11,0,0,9,10,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400681 : Forces 13 101 14 [3,1,0,11,0,9,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400682 : Forces 13 101 14 [3,1,13,11,0,9,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step400683 : Forces 13 101 14 [3,1,0,11,13,9,10,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step400684 : Forces 13 101 14 [3,1,0,11,0,9,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step342667 : Forces 13 101 13 [3,1,0,11,0,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400682⟩, True.intro⟩, step400683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246487 : Forces 13 101 12 [3,1,0,11,0,9,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342667
  decide +kernel

theorem step400685 : Forces 13 101 14 [3,1,0,0,11,9,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step400686 : Forces 13 101 14 [3,1,13,0,11,9,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step430846 : Forces 13 101 15 [3,1,0,13,11,9,10,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430847 : Forces 13 101 15 [3,1,14,13,11,9,10,7,5,0,6,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step430848 : Forces 13 101 15 [3,1,0,13,11,9,10,7,5,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step400687 : Forces 13 101 14 [3,1,0,13,11,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400688 : Forces 13 101 14 [3,1,0,0,11,9,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step342668 : Forces 13 101 13 [3,1,0,0,11,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400686⟩, step400687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246488 : Forces 13 101 12 [3,1,0,0,11,9,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342668
  decide +kernel

theorem step246489 : Forces 13 101 12 [3,1,0,0,0,9,10,7,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step161345 : Forces 13 101 11 [3,1,0,0,0,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246486⟩, step246487⟩, step246488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161346 : Forces 13 101 11 [3,1,0,0,0,9,0,7,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96388 : Forces 13 101 10 [3,1,0,0,0,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step161341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161342⟩, step161343⟩, step161344⟩, True.intro⟩, step161345⟩, True.intro⟩, True.intro⟩, step161346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161347 : Forces 13 101 11 [3,1,0,0,0,0,9,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step161348 : Forces 13 101 11 [3,1,10,0,0,0,9,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step246490 : Forces 13 101 12 [3,1,0,10,0,0,9,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246491 : Forces 13 101 12 [3,1,11,10,0,0,9,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step246492 : Forces 13 101 12 [3,1,0,10,11,0,9,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step400689 : Forces 13 101 14 [3,1,0,10,0,11,9,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400690 : Forces 13 101 14 [3,1,13,10,0,11,9,7,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step430849 : Forces 13 101 15 [3,1,0,10,13,11,9,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430850 : Forces 13 101 15 [3,1,14,10,13,11,9,7,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step430851 : Forces 13 101 15 [3,1,0,10,13,11,9,7,5,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step400691 : Forces 13 101 14 [3,1,0,10,13,11,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400692 : Forces 13 101 14 [3,1,0,10,0,11,9,7,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step342669 : Forces 13 101 13 [3,1,0,10,0,11,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400690⟩, True.intro⟩, step400691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246493 : Forces 13 101 12 [3,1,0,10,0,11,9,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342669
  decide +kernel

theorem step246494 : Forces 13 101 12 [3,1,0,10,0,0,9,7,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161349 : Forces 13 101 11 [3,1,0,10,0,0,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246491⟩, True.intro⟩, step246492⟩, step246493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246495 : Forces 13 101 12 [3,1,0,0,10,0,9,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step246496 : Forces 13 101 12 [3,1,11,0,10,0,9,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step246497 : Forces 13 101 12 [3,1,0,11,10,0,9,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step246498 : Forces 13 101 12 [3,1,0,0,10,11,9,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step246499 : Forces 13 101 12 [3,1,0,0,10,0,9,7,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161350 : Forces 13 101 11 [3,1,0,0,10,0,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246496⟩, step246497⟩, True.intro⟩, step246498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246500 : Forces 13 101 12 [3,1,0,0,0,10,9,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246501 : Forces 13 101 12 [3,1,11,0,0,10,9,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step400693 : Forces 13 101 14 [3,1,0,11,0,10,9,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400694 : Forces 13 101 14 [3,1,13,11,0,10,9,7,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e2948),(4285,p 0x294a)] ?_
  decide +kernel

theorem step430852 : Forces 13 101 15 [3,1,0,11,13,10,9,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430853 : Forces 13 101 15 [3,1,14,11,13,10,9,7,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step430854 : Forces 13 101 15 [3,1,0,11,13,10,9,7,5,14,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step400695 : Forces 13 101 14 [3,1,0,11,13,10,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step430852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400696 : Forces 13 101 14 [3,1,0,11,0,10,9,7,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step342670 : Forces 13 101 13 [3,1,0,11,0,10,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step400693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400694⟩, True.intro⟩, step400695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246502 : Forces 13 101 12 [3,1,0,11,0,10,9,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step342670
  decide +kernel

theorem step246503 : Forces 13 101 12 [3,1,0,0,11,10,9,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step246504 : Forces 13 101 12 [3,1,0,0,0,10,9,7,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step161351 : Forces 13 101 11 [3,1,0,0,0,10,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step246500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246501⟩, step246502⟩, step246503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161352 : Forces 13 101 11 [3,1,0,0,0,0,9,7,5,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step96389 : Forces 13 101 10 [3,1,0,0,0,0,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step161347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161348⟩, step161349⟩, step161350⟩, step161351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96390 : Forces 13 101 10 [3,1,0,0,0,0,0,7,5,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step47006 : Forces 13 101 9 [3,1,0,0,0,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step96384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96385⟩, step96386⟩, step96387⟩, step96388⟩, step96389⟩, True.intro⟩, True.intro⟩, step96390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20505 : Forces 13 101 8 [3,1,0,0,0,0,0,7,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47006
  decide +kernel

theorem step20506 : Forces 13 101 8 [3,1,0,0,0,0,0,0,5,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step9202 : Forces 13 101 7 [3,1,0,0,0,0,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f2c518828c2),(1,p 0x3262d46534d13cd24418820c2),(1,p 0x3262d44d344f34b1c318818c2)] ?_
  decide +kernel

theorem step9203 : Forces 13 101 7 [3,1,6,0,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(161,p 0x19316a32caa9a268c41862082902),(323,p 0x19316a32aa689e68a41852082102),(484,p 0x19316a32aa689e58a41852082102),(645,p 0xc98b5154d13cd24420c2104),(322,p 0x19316a2a89e79a2108),(1130,p 0x2279a294a)] ?_
  decide +kernel

theorem step20507 : Forces 13 101 8 [3,1,0,6,0,0,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step20508 : Forces 13 101 8 [3,1,7,6,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step47007 : Forces 13 101 9 [3,1,0,6,7,0,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step47008 : Forces 13 101 9 [3,1,8,6,7,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step96391 : Forces 13 101 10 [3,1,0,6,7,8,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step96392 : Forces 13 101 10 [3,1,9,6,7,8,0,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step96393 : Forces 13 101 10 [3,1,0,6,7,8,9,0,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d46592907128308414420834618830c2),(179,p 0xc98b51954841c420c2c518820c2),(536,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step96394 : Forces 13 101 10 [3,1,0,6,7,8,0,9,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96395 : Forces 13 101 10 [3,1,0,6,7,8,0,0,9,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d4316932a92730839439c834618830c2),(834,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step96396 : Forces 13 101 10 [3,1,0,6,7,8,0,0,0,5,9,2] [] Required := by
  refine priced 20 [(1,p 0xcb2a92730839441c834618830c2),(1,p 0xcaa890730739439c82c518820c2),(3,p 0x9a239ce)] ?_
  decide +kernel

theorem step47009 : Forces 13 101 9 [3,1,0,6,7,8,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96393⟩, step96394⟩, step96395⟩, True.intro⟩, step96396⟩, True.intro⟩
  decide +kernel

theorem step96397 : Forces 13 101 10 [3,1,0,6,7,0,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96398 : Forces 13 101 10 [3,1,9,6,7,0,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step96399 : Forces 13 101 10 [3,1,0,6,7,9,8,0,0,5,0,2] [] Required := by
  refine priced 9998 [(370,p 0x3262d46592907128308414420834618828c2),(741,p 0x19316a32a928388418420a2c518820c2),(370,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step96400 : Forces 13 101 10 [3,1,0,6,7,0,8,9,0,5,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96401 : Forces 13 101 10 [3,1,0,6,7,0,8,0,9,5,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step161353 : Forces 13 101 11 [3,1,0,6,7,0,8,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step161354 : Forces 13 101 11 [3,1,10,6,7,0,8,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342671 : Forces 13 101 13 [3,1,0,6,7,10,8,0,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step342672 : Forces 13 101 13 [3,1,12,6,7,10,8,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443892 : Forces 13 101 16 [3,1,0,6,7,10,8,12,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443893 : Forces 13 101 16 [3,1,15,6,7,10,8,12,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443894 : Forces 13 101 16 [3,1,0,6,7,10,8,12,15,5,9,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step430855 : Forces 13 101 15 [3,1,0,6,7,10,8,12,0,5,9,2] [] Required := by
  refine splitGap ?_ step443892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400697 : Forces 13 101 14 [3,1,0,6,7,10,8,12,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430855
  decide +kernel

theorem step342673 : Forces 13 101 13 [3,1,0,6,7,10,8,12,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step400697
  decide +kernel

theorem step342674 : Forces 13 101 13 [3,1,0,6,7,10,8,0,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246505 : Forces 13 101 12 [3,1,0,6,7,10,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step342671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342673⟩, step342674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161355 : Forces 13 101 11 [3,1,0,6,7,10,8,0,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246505
  decide +kernel

theorem step161356 : Forces 13 101 11 [3,1,0,6,7,0,8,10,0,5,9,2] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(370,p 0x318c)] ?_
  decide +kernel

theorem step161357 : Forces 13 101 11 [3,1,0,6,7,0,8,0,10,5,9,2] [] Required := by
  refine priced 25 [(1,p 0x32520e4c831439882c518828c2),(2,p 0x2a520e44731439882c518820c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step96402 : Forces 13 101 10 [3,1,0,6,7,0,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161354⟩, True.intro⟩, True.intro⟩, step161355⟩, True.intro⟩, step161356⟩, step161357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47010 : Forces 13 101 9 [3,1,0,6,7,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96398⟩, True.intro⟩, True.intro⟩, step96399⟩, True.intro⟩, step96400⟩, step96401⟩, True.intro⟩, step96402⟩, True.intro⟩
  decide +kernel

theorem step47011 : Forces 13 101 9 [3,1,0,6,7,0,0,8,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47012 : Forces 13 101 9 [3,1,0,6,7,0,0,0,8,5,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step47013 : Forces 13 101 9 [3,1,0,6,7,0,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step20509 : Forces 13 101 8 [3,1,0,6,7,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47008⟩, True.intro⟩, True.intro⟩, step47009⟩, step47010⟩, step47011⟩, step47012⟩, True.intro⟩, step47013⟩, True.intro⟩
  decide +kernel

end Pure13L101
