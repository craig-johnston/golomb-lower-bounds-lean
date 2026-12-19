import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10701 : Forces 13 101 8 [1,2,0,5,0,0,0,0,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step10702 : Forces 13 101 8 [1,2,7,5,0,0,0,0,6,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb262926534d11ca40a51852882942),(1,p 0x1964c5249a689e3148),(1,p 0x64c5289a279a2948)] ?_
  decide +kernel

theorem step10703 : Forces 13 101 8 [1,2,0,5,7,0,0,0,6,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0xcb262926534c831439882c518828c2),(278,p 0xcb2629255344731439882c518828c2),(556,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step23131 : Forces 13 101 9 [1,2,0,5,0,7,0,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23132 : Forces 13 101 9 [1,2,8,5,0,7,0,0,6,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65931493299273111ca40a51852882942),(1,p 0xcb262924d320e61e3148),(1,p 0x3262944d11ce61a2948)] ?_
  decide +kernel

theorem step23133 : Forces 13 101 9 [1,2,0,5,8,7,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step23134 : Forces 13 101 9 [1,2,0,5,0,7,8,0,6,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23135 : Forces 13 101 9 [1,2,0,5,0,7,0,8,6,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23136 : Forces 13 101 9 [1,2,0,5,0,7,0,0,6,8,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step51624 : Forces 13 101 10 [1,2,0,5,0,7,0,0,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51625 : Forces 13 101 10 [1,2,9,5,0,7,0,0,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51626 : Forces 13 101 10 [1,2,0,5,9,7,0,0,6,0,8,4] [] Required := by
  refine priced 10002 [(139,p 0x19314932b94730939441c834618830c2),(417,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step51627 : Forces 13 101 10 [1,2,0,5,0,7,9,0,6,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step102634 : Forces 13 101 11 [1,2,0,5,0,7,0,9,6,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102635 : Forces 13 101 11 [1,2,10,5,0,7,0,9,6,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102636 : Forces 13 101 11 [1,2,0,5,10,7,0,9,6,0,8,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step102637 : Forces 13 101 11 [1,2,0,5,0,7,10,9,6,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step102638 : Forces 13 101 11 [1,2,0,5,0,7,0,9,6,10,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51628 : Forces 13 101 10 [1,2,0,5,0,7,0,9,6,0,8,4] [] Required := by
  refine splitGap ?_ step102634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102635⟩, True.intro⟩, step102636⟩, True.intro⟩, step102637⟩, True.intro⟩, True.intro⟩, step102638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102639 : Forces 13 101 11 [1,2,0,5,0,7,0,0,6,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102640 : Forces 13 101 11 [1,2,10,5,0,7,0,0,6,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102641 : Forces 13 101 11 [1,2,0,5,10,7,0,0,6,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step102642 : Forces 13 101 11 [1,2,0,5,0,7,10,0,6,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102643 : Forces 13 101 11 [1,2,0,5,0,7,0,10,6,9,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51629 : Forces 13 101 10 [1,2,0,5,0,7,0,0,6,9,8,4] [] Required := by
  refine splitGap ?_ step102639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102640⟩, True.intro⟩, step102641⟩, True.intro⟩, step102642⟩, step102643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23137 : Forces 13 101 9 [1,2,0,5,0,7,0,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step51624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51625⟩, True.intro⟩, step51626⟩, True.intro⟩, step51627⟩, step51628⟩, True.intro⟩, step51629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10704 : Forces 13 101 8 [1,2,0,5,0,7,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23132⟩, True.intro⟩, step23133⟩, True.intro⟩, step23134⟩, step23135⟩, True.intro⟩, step23136⟩, step23137⟩, True.intro⟩
  decide +kernel

theorem step10705 : Forces 13 101 8 [1,2,0,5,0,0,7,0,6,0,0,4] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step10706 : Forces 13 101 8 [1,2,0,5,0,0,0,7,6,0,0,4] [] Required := by
  refine priced 10005 [(219,p 0xcb2629231482a9a2394834618830c2),(601,p 0xcb2629231482a9a239482c518828c2),(164,p 0xcb262922d482699a314824418820c2),(164,p 0x65729492689a294824418820c2),(327,p 0xb5ac318c)] ?_
  decide +kernel

theorem step10707 : Forces 13 101 8 [1,2,0,5,0,0,0,0,6,7,0,4] [] Required := by
  refine priced 10000 [(769,p 0xc98b50c5a4caa99e39482c518828c2),(257,p 0xc98b50c5a4aa689e394824418820c2),(256,p 0xc98b50c5a49a279e314824418820c2),(256,p 0xb5ac79a294a),(513,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23138 : Forces 13 101 9 [1,2,0,5,0,0,0,0,6,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step23139 : Forces 13 101 9 [1,2,8,5,0,0,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step51630 : Forces 13 101 10 [1,2,0,5,8,0,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step51631 : Forces 13 101 10 [1,2,9,5,8,0,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102644 : Forces 13 101 11 [1,2,0,5,8,9,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step102645 : Forces 13 101 11 [1,2,10,5,8,9,0,0,6,0,7,4] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step255949 : Forces 13 101 13 [1,2,0,5,8,9,10,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255950 : Forces 13 101 13 [1,2,12,5,8,9,10,0,6,0,7,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step255951 : Forces 13 101 13 [1,2,0,5,8,9,10,12,6,0,7,4] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step255952 : Forces 13 101 13 [1,2,0,5,8,9,10,0,6,12,7,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step168527 : Forces 13 101 12 [1,2,0,5,8,9,10,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step255949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255951⟩, True.intro⟩, step255952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102646 : Forces 13 101 11 [1,2,0,5,8,9,10,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168527
  decide +kernel

theorem step102647 : Forces 13 101 11 [1,2,0,5,8,9,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step102648 : Forces 13 101 11 [1,2,0,5,8,9,0,0,6,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step51632 : Forces 13 101 10 [1,2,0,5,8,9,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step102644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102646⟩, step102647⟩, True.intro⟩, step102648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51633 : Forces 13 101 10 [1,2,0,5,8,0,9,0,6,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step51634 : Forces 13 101 10 [1,2,0,5,8,0,0,9,6,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step51635 : Forces 13 101 10 [1,2,0,5,8,0,0,0,6,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x65544731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step23140 : Forces 13 101 9 [1,2,0,5,8,0,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step51630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51631⟩, True.intro⟩, True.intro⟩, step51632⟩, step51633⟩, step51634⟩, True.intro⟩, step51635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51636 : Forces 13 101 10 [1,2,0,5,0,8,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51637 : Forces 13 101 10 [1,2,9,5,0,8,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102649 : Forces 13 101 11 [1,2,0,5,9,8,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step102650 : Forces 13 101 11 [1,2,10,5,9,8,0,0,6,0,7,4] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step255953 : Forces 13 101 13 [1,2,0,5,9,8,10,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255954 : Forces 13 101 13 [1,2,12,5,9,8,10,0,6,0,7,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step255955 : Forces 13 101 13 [1,2,0,5,9,8,10,12,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step255956 : Forces 13 101 13 [1,2,0,5,9,8,10,0,6,12,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168528 : Forces 13 101 12 [1,2,0,5,9,8,10,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step255953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255955⟩, True.intro⟩, step255956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102651 : Forces 13 101 11 [1,2,0,5,9,8,10,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168528
  decide +kernel

theorem step102652 : Forces 13 101 11 [1,2,0,5,9,8,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step102653 : Forces 13 101 11 [1,2,0,5,9,8,0,0,6,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step51638 : Forces 13 101 10 [1,2,0,5,9,8,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step102649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102651⟩, step102652⟩, True.intro⟩, step102653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102654 : Forces 13 101 11 [1,2,0,5,0,8,9,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step102655 : Forces 13 101 11 [1,2,10,5,0,8,9,0,6,0,7,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step255957 : Forces 13 101 13 [1,2,0,5,10,8,9,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255958 : Forces 13 101 13 [1,2,12,5,10,8,9,0,6,0,7,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step255959 : Forces 13 101 13 [1,2,0,5,10,8,9,12,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255960 : Forces 13 101 13 [1,2,0,5,10,8,9,0,6,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step168529 : Forces 13 101 12 [1,2,0,5,10,8,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step255957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255959⟩, True.intro⟩, step255960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102656 : Forces 13 101 11 [1,2,0,5,10,8,9,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168529
  decide +kernel

theorem step255961 : Forces 13 101 13 [1,2,0,5,0,8,9,10,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255962 : Forces 13 101 13 [1,2,12,5,0,8,9,10,6,0,7,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step255963 : Forces 13 101 13 [1,2,0,5,12,8,9,10,6,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step255964 : Forces 13 101 13 [1,2,0,5,0,8,9,10,6,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step168530 : Forces 13 101 12 [1,2,0,5,0,8,9,10,6,0,7,4] [] Required := by
  refine splitGap ?_ step255961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255962⟩, True.intro⟩, step255963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102657 : Forces 13 101 11 [1,2,0,5,0,8,9,10,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168530
  decide +kernel

theorem step102658 : Forces 13 101 11 [1,2,0,5,0,8,9,0,6,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step51639 : Forces 13 101 10 [1,2,0,5,0,8,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step102654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102655⟩, True.intro⟩, step102656⟩, True.intro⟩, True.intro⟩, step102657⟩, True.intro⟩, step102658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102659 : Forces 13 101 11 [1,2,0,5,0,8,0,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102660 : Forces 13 101 11 [1,2,10,5,0,8,0,9,6,0,7,4] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step102661 : Forces 13 101 11 [1,2,0,5,10,8,0,9,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step255965 : Forces 13 101 13 [1,2,0,5,0,8,10,9,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255966 : Forces 13 101 13 [1,2,12,5,0,8,10,9,6,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step255967 : Forces 13 101 13 [1,2,0,5,12,8,10,9,6,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step255968 : Forces 13 101 13 [1,2,0,5,0,8,10,9,6,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step168531 : Forces 13 101 12 [1,2,0,5,0,8,10,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step255965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255966⟩, True.intro⟩, step255967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102662 : Forces 13 101 11 [1,2,0,5,0,8,10,9,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168531
  decide +kernel

theorem step102663 : Forces 13 101 11 [1,2,0,5,0,8,0,9,6,10,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51640 : Forces 13 101 10 [1,2,0,5,0,8,0,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step102659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102660⟩, True.intro⟩, step102661⟩, True.intro⟩, step102662⟩, True.intro⟩, True.intro⟩, step102663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102664 : Forces 13 101 11 [1,2,0,5,0,8,0,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102665 : Forces 13 101 11 [1,2,10,5,0,8,0,0,6,9,7,4] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step102666 : Forces 13 101 11 [1,2,0,5,10,8,0,0,6,9,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step102667 : Forces 13 101 11 [1,2,0,5,0,8,10,0,6,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step102668 : Forces 13 101 11 [1,2,0,5,0,8,0,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step51641 : Forces 13 101 10 [1,2,0,5,0,8,0,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step102664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102665⟩, True.intro⟩, step102666⟩, True.intro⟩, step102667⟩, step102668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23141 : Forces 13 101 9 [1,2,0,5,0,8,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step51636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51637⟩, True.intro⟩, step51638⟩, True.intro⟩, step51639⟩, step51640⟩, True.intro⟩, step51641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51642 : Forces 13 101 10 [1,2,0,5,0,0,8,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51643 : Forces 13 101 10 [1,2,9,5,0,0,8,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102669 : Forces 13 101 11 [1,2,0,5,9,0,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102670 : Forces 13 101 11 [1,2,10,5,9,0,8,0,6,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step255969 : Forces 13 101 13 [1,2,0,5,9,10,8,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255970 : Forces 13 101 13 [1,2,12,5,9,10,8,0,6,0,7,4] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step255971 : Forces 13 101 13 [1,2,0,5,9,10,8,12,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step255972 : Forces 13 101 13 [1,2,0,5,9,10,8,0,6,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step168532 : Forces 13 101 12 [1,2,0,5,9,10,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step255969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255971⟩, True.intro⟩, step255972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102671 : Forces 13 101 11 [1,2,0,5,9,10,8,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168532
  decide +kernel

theorem step102672 : Forces 13 101 11 [1,2,0,5,9,0,8,10,6,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step102673 : Forces 13 101 11 [1,2,0,5,9,0,8,0,6,10,7,4] [] Required := by
  refine priced 9999 [(833,p 0x32520e4c731439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2),(1389,p 0x318c)] ?_
  decide +kernel

theorem step51644 : Forces 13 101 10 [1,2,0,5,9,0,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step102669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102670⟩, True.intro⟩, True.intro⟩, step102671⟩, True.intro⟩, step102672⟩, True.intro⟩, step102673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102674 : Forces 13 101 11 [1,2,0,5,0,9,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step102675 : Forces 13 101 11 [1,2,10,5,0,9,8,0,6,0,7,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step255973 : Forces 13 101 13 [1,2,0,5,10,9,8,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255974 : Forces 13 101 13 [1,2,12,5,10,9,8,0,6,0,7,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step255975 : Forces 13 101 13 [1,2,0,5,10,9,8,12,6,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step255976 : Forces 13 101 13 [1,2,0,5,10,9,8,0,6,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step168533 : Forces 13 101 12 [1,2,0,5,10,9,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step255973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255975⟩, True.intro⟩, step255976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102676 : Forces 13 101 11 [1,2,0,5,10,9,8,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168533
  decide +kernel

theorem step255977 : Forces 13 101 13 [1,2,0,5,0,9,8,10,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255978 : Forces 13 101 13 [1,2,12,5,0,9,8,10,6,0,7,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step255979 : Forces 13 101 13 [1,2,0,5,12,9,8,10,6,0,7,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step255980 : Forces 13 101 13 [1,2,0,5,0,9,8,10,6,12,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168534 : Forces 13 101 12 [1,2,0,5,0,9,8,10,6,0,7,4] [] Required := by
  refine splitGap ?_ step255977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255978⟩, True.intro⟩, step255979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102677 : Forces 13 101 11 [1,2,0,5,0,9,8,10,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168534
  decide +kernel

theorem step102678 : Forces 13 101 11 [1,2,0,5,0,9,8,0,6,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step51645 : Forces 13 101 10 [1,2,0,5,0,9,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step102674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102675⟩, True.intro⟩, step102676⟩, True.intro⟩, True.intro⟩, step102677⟩, True.intro⟩, step102678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102679 : Forces 13 101 11 [1,2,0,5,0,0,8,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step102680 : Forces 13 101 11 [1,2,10,5,0,0,8,9,6,0,7,4] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step102681 : Forces 13 101 11 [1,2,0,5,10,0,8,9,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step255981 : Forces 13 101 13 [1,2,0,5,0,10,8,9,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255982 : Forces 13 101 13 [1,2,12,5,0,10,8,9,6,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step255983 : Forces 13 101 13 [1,2,0,5,12,10,8,9,6,0,7,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step255984 : Forces 13 101 13 [1,2,0,5,0,10,8,9,6,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step168535 : Forces 13 101 12 [1,2,0,5,0,10,8,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step255981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255982⟩, True.intro⟩, step255983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102682 : Forces 13 101 11 [1,2,0,5,0,10,8,9,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168535
  decide +kernel

theorem step102683 : Forces 13 101 11 [1,2,0,5,0,0,8,9,6,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step51646 : Forces 13 101 10 [1,2,0,5,0,0,8,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step102679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102680⟩, True.intro⟩, step102681⟩, step102682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51647 : Forces 13 101 10 [1,2,0,5,0,0,8,0,6,9,7,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23142 : Forces 13 101 9 [1,2,0,5,0,0,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step51642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51643⟩, True.intro⟩, step51644⟩, step51645⟩, True.intro⟩, step51646⟩, True.intro⟩, step51647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51648 : Forces 13 101 10 [1,2,0,5,0,0,0,8,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step51649 : Forces 13 101 10 [1,2,9,5,0,0,0,8,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51650 : Forces 13 101 10 [1,2,0,5,9,0,0,8,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step102684 : Forces 13 101 11 [1,2,0,5,0,9,0,8,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102685 : Forces 13 101 11 [1,2,10,5,0,9,0,8,6,0,7,4] [] Required := by
  refine priced 5 [(1,p 0xc96a4911ce61a2948),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step102686 : Forces 13 101 11 [1,2,0,5,10,9,0,8,6,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step255985 : Forces 13 101 13 [1,2,0,5,0,9,10,8,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255986 : Forces 13 101 13 [1,2,12,5,0,9,10,8,6,0,7,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255987 : Forces 13 101 13 [1,2,0,5,12,9,10,8,6,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step255988 : Forces 13 101 13 [1,2,0,5,0,9,10,8,6,12,7,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step168536 : Forces 13 101 12 [1,2,0,5,0,9,10,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step255985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255986⟩, True.intro⟩, step255987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102687 : Forces 13 101 11 [1,2,0,5,0,9,10,8,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168536
  decide +kernel

theorem step102688 : Forces 13 101 11 [1,2,0,5,0,9,0,8,6,10,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51651 : Forces 13 101 10 [1,2,0,5,0,9,0,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step102684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102685⟩, True.intro⟩, step102686⟩, True.intro⟩, step102687⟩, True.intro⟩, True.intro⟩, step102688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102689 : Forces 13 101 11 [1,2,0,5,0,0,9,8,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step102690 : Forces 13 101 11 [1,2,10,5,0,0,9,8,6,0,7,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step102691 : Forces 13 101 11 [1,2,0,5,10,0,9,8,6,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step255989 : Forces 13 101 13 [1,2,0,5,0,10,9,8,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255990 : Forces 13 101 13 [1,2,12,5,0,10,9,8,6,0,7,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255991 : Forces 13 101 13 [1,2,0,5,12,10,9,8,6,0,7,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step255992 : Forces 13 101 13 [1,2,0,5,0,10,9,8,6,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step168537 : Forces 13 101 12 [1,2,0,5,0,10,9,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step255989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255990⟩, True.intro⟩, step255991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102692 : Forces 13 101 11 [1,2,0,5,0,10,9,8,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168537
  decide +kernel

theorem step102693 : Forces 13 101 11 [1,2,0,5,0,0,9,8,6,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step51652 : Forces 13 101 10 [1,2,0,5,0,0,9,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step102689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102690⟩, True.intro⟩, step102691⟩, step102692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51653 : Forces 13 101 10 [1,2,0,5,0,0,0,8,6,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step23143 : Forces 13 101 9 [1,2,0,5,0,0,0,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step51648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51649⟩, True.intro⟩, step51650⟩, step51651⟩, step51652⟩, True.intro⟩, True.intro⟩, step51653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23144 : Forces 13 101 9 [1,2,0,5,0,0,0,0,6,8,7,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10708 : Forces 13 101 8 [1,2,0,5,0,0,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step23138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23139⟩, True.intro⟩, step23140⟩, step23141⟩, step23142⟩, step23143⟩, True.intro⟩, step23144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4299 : Forces 13 101 7 [1,2,0,5,0,0,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step10701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10702⟩, True.intro⟩, step10703⟩, step10704⟩, step10705⟩, step10706⟩, True.intro⟩, step10707⟩, step10708⟩, True.intro⟩
  decide +kernel

theorem step10709 : Forces 13 101 8 [1,2,0,5,0,0,0,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step10710 : Forces 13 101 8 [1,2,7,5,0,0,0,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step10711 : Forces 13 101 8 [1,2,0,5,7,0,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(256,p 0xc98b5196554c8314418834618830c2),(513,p 0xc98b5195d544831439882c518828c2),(257,p 0xc98b51955344731439882c518828c2),(769,p 0x192d6a2689e318c)] ?_
  decide +kernel

end Pure13L101
