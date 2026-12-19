import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98469 : Forces 13 101 10 [3,5,0,1,0,0,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98470 : Forces 13 101 10 [3,5,9,1,0,0,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step98471 : Forces 13 101 10 [3,5,0,1,9,0,7,0,0,0,4,2] [] Required := by
  refine priced 9997 [(357,p 0x32cb2520e4c8314418834518828c2),(714,p 0x32caa4a0e44731439882c518828c2),(1072,p 0x154c8420318c),(357,p 0xa5284210)] ?_
  decide +kernel

theorem step164517 : Forces 13 101 11 [3,5,0,1,0,9,7,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164518 : Forces 13 101 11 [3,5,10,1,0,9,7,0,0,0,4,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step164519 : Forces 13 101 11 [3,5,0,1,10,9,7,0,0,0,4,2] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251629 : Forces 13 101 12 [3,5,0,1,0,9,7,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251630 : Forces 13 101 12 [3,5,11,1,0,9,7,10,0,0,4,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step251631 : Forces 13 101 12 [3,5,0,1,11,9,7,10,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step348041 : Forces 13 101 13 [3,5,0,1,0,9,7,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348042 : Forces 13 101 13 [3,5,12,1,0,9,7,10,11,0,4,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step348043 : Forces 13 101 13 [3,5,0,1,12,9,7,10,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step348044 : Forces 13 101 13 [3,5,0,1,0,9,7,10,11,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251632 : Forces 13 101 12 [3,5,0,1,0,9,7,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step348041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348042⟩, True.intro⟩, step348043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251633 : Forces 13 101 12 [3,5,0,1,0,9,7,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164520 : Forces 13 101 11 [3,5,0,1,0,9,7,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step251629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251630⟩, True.intro⟩, step251631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251632⟩, step251633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251634 : Forces 13 101 12 [3,5,0,1,0,9,7,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251635 : Forces 13 101 12 [3,5,11,1,0,9,7,0,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step251636 : Forces 13 101 12 [3,5,0,1,11,9,7,0,10,0,4,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a4992907128308414420834518828c2),(833,p 0x32629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step348045 : Forces 13 101 13 [3,5,0,1,0,9,7,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348046 : Forces 13 101 13 [3,5,12,1,0,9,7,11,10,0,4,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step348047 : Forces 13 101 13 [3,5,0,1,12,9,7,11,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step348048 : Forces 13 101 13 [3,5,0,1,0,9,7,11,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step251637 : Forces 13 101 12 [3,5,0,1,0,9,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step348045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348046⟩, True.intro⟩, step348047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251638 : Forces 13 101 12 [3,5,0,1,0,9,7,0,10,11,4,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164521 : Forces 13 101 11 [3,5,0,1,0,9,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step251634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251635⟩, True.intro⟩, step251636⟩, True.intro⟩, True.intro⟩, step251637⟩, True.intro⟩, step251638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164522 : Forces 13 101 11 [3,5,0,1,0,9,7,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step98472 : Forces 13 101 10 [3,5,0,1,0,9,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step164517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164518⟩, True.intro⟩, step164519⟩, True.intro⟩, True.intro⟩, step164520⟩, step164521⟩, step164522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164523 : Forces 13 101 11 [3,5,0,1,0,0,7,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164524 : Forces 13 101 11 [3,5,10,1,0,0,7,9,0,0,4,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step164525 : Forces 13 101 11 [3,5,0,1,10,0,7,9,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step251639 : Forces 13 101 12 [3,5,0,1,0,10,7,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251640 : Forces 13 101 12 [3,5,11,1,0,10,7,9,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step251641 : Forces 13 101 12 [3,5,0,1,11,10,7,9,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step348049 : Forces 13 101 13 [3,5,0,1,0,10,7,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348050 : Forces 13 101 13 [3,5,12,1,0,10,7,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step348051 : Forces 13 101 13 [3,5,0,1,12,10,7,9,11,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step348052 : Forces 13 101 13 [3,5,0,1,0,10,7,9,11,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step251642 : Forces 13 101 12 [3,5,0,1,0,10,7,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step348049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348050⟩, True.intro⟩, step348051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251643 : Forces 13 101 12 [3,5,0,1,0,10,7,9,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164526 : Forces 13 101 11 [3,5,0,1,0,10,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step251639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251640⟩, True.intro⟩, step251641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251642⟩, step251643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251644 : Forces 13 101 12 [3,5,0,1,0,0,7,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251645 : Forces 13 101 12 [3,5,11,1,0,0,7,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step251646 : Forces 13 101 12 [3,5,0,1,11,0,7,9,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step348053 : Forces 13 101 13 [3,5,0,1,0,11,7,9,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348054 : Forces 13 101 13 [3,5,12,1,0,11,7,9,10,0,4,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step348055 : Forces 13 101 13 [3,5,0,1,12,11,7,9,10,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step348056 : Forces 13 101 13 [3,5,0,1,0,11,7,9,10,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step251647 : Forces 13 101 12 [3,5,0,1,0,11,7,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step348053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348054⟩, True.intro⟩, step348055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251648 : Forces 13 101 12 [3,5,0,1,0,0,7,9,10,11,4,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step164527 : Forces 13 101 11 [3,5,0,1,0,0,7,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step251644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251645⟩, True.intro⟩, step251646⟩, step251647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164528 : Forces 13 101 11 [3,5,0,1,0,0,7,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step98473 : Forces 13 101 10 [3,5,0,1,0,0,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step164523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164524⟩, True.intro⟩, step164525⟩, step164526⟩, True.intro⟩, True.intro⟩, step164527⟩, step164528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164529 : Forces 13 101 11 [3,5,0,1,0,0,7,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164530 : Forces 13 101 11 [3,5,10,1,0,0,7,0,9,0,4,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e44f18a40a51852882942),(833,p 0x3252924c941c79a2948),(278,p 0x21081a294a)] ?_
  decide +kernel

theorem step164531 : Forces 13 101 11 [3,5,0,1,10,0,7,0,9,0,4,2] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step251649 : Forces 13 101 12 [3,5,0,1,0,10,7,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251650 : Forces 13 101 12 [3,5,11,1,0,10,7,0,9,0,4,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step251651 : Forces 13 101 12 [3,5,0,1,11,10,7,0,9,0,4,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a4992907128308414420834518828c2),(833,p 0x32629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step348057 : Forces 13 101 13 [3,5,0,1,0,10,7,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348058 : Forces 13 101 13 [3,5,12,1,0,10,7,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step348059 : Forces 13 101 13 [3,5,0,1,12,10,7,11,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step348060 : Forces 13 101 13 [3,5,0,1,0,10,7,11,9,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step251652 : Forces 13 101 12 [3,5,0,1,0,10,7,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step348057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348058⟩, True.intro⟩, step348059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251653 : Forces 13 101 12 [3,5,0,1,0,10,7,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164532 : Forces 13 101 11 [3,5,0,1,0,10,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step251649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251650⟩, True.intro⟩, step251651⟩, True.intro⟩, True.intro⟩, step251652⟩, True.intro⟩, step251653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251654 : Forces 13 101 12 [3,5,0,1,0,0,7,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251655 : Forces 13 101 12 [3,5,11,1,0,0,7,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step251656 : Forces 13 101 12 [3,5,0,1,11,0,7,10,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step348061 : Forces 13 101 13 [3,5,0,1,0,11,7,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348062 : Forces 13 101 13 [3,5,12,1,0,11,7,10,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step348063 : Forces 13 101 13 [3,5,0,1,12,11,7,10,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step348064 : Forces 13 101 13 [3,5,0,1,0,11,7,10,9,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step251657 : Forces 13 101 12 [3,5,0,1,0,11,7,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step348061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348062⟩, True.intro⟩, step348063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251658 : Forces 13 101 12 [3,5,0,1,0,0,7,10,9,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164533 : Forces 13 101 11 [3,5,0,1,0,0,7,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step251654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251655⟩, True.intro⟩, step251656⟩, step251657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164534 : Forces 13 101 11 [3,5,0,1,0,0,7,0,9,10,4,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98474 : Forces 13 101 10 [3,5,0,1,0,0,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step164529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164530⟩, True.intro⟩, step164531⟩, step164532⟩, True.intro⟩, step164533⟩, True.intro⟩, step164534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164535 : Forces 13 101 11 [3,5,0,1,0,0,7,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164536 : Forces 13 101 11 [3,5,10,1,0,0,7,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step164537 : Forces 13 101 11 [3,5,0,1,10,0,7,0,0,9,4,2] [] Required := by
  refine priced 25 [(1,p 0xcb2520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step251659 : Forces 13 101 12 [3,5,0,1,0,10,7,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step251660 : Forces 13 101 12 [3,5,11,1,0,10,7,0,0,9,4,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step251661 : Forces 13 101 12 [3,5,0,1,11,10,7,0,0,9,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x194c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step348065 : Forces 13 101 13 [3,5,0,1,0,10,7,11,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348066 : Forces 13 101 13 [3,5,12,1,0,10,7,11,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348067 : Forces 13 101 13 [3,5,0,1,12,10,7,11,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348068 : Forces 13 101 13 [3,5,0,1,0,10,7,11,12,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step251662 : Forces 13 101 12 [3,5,0,1,0,10,7,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step348065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348066⟩, True.intro⟩, step348067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251663 : Forces 13 101 12 [3,5,0,1,0,10,7,0,11,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164538 : Forces 13 101 11 [3,5,0,1,0,10,7,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step251659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251660⟩, True.intro⟩, step251661⟩, True.intro⟩, True.intro⟩, step251662⟩, step251663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251664 : Forces 13 101 12 [3,5,0,1,0,0,7,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251665 : Forces 13 101 12 [3,5,11,1,0,0,7,10,0,9,4,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step251666 : Forces 13 101 12 [3,5,0,1,11,0,7,10,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0x64a4a04a4e44731439882c518828c2),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step348069 : Forces 13 101 13 [3,5,0,1,0,11,7,10,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348070 : Forces 13 101 13 [3,5,12,1,0,11,7,10,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348071 : Forces 13 101 13 [3,5,0,1,12,11,7,10,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348072 : Forces 13 101 13 [3,5,0,1,0,11,7,10,12,9,4,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step251667 : Forces 13 101 12 [3,5,0,1,0,11,7,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step348069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348070⟩, True.intro⟩, step348071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251668 : Forces 13 101 12 [3,5,0,1,0,0,7,10,11,9,4,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step164539 : Forces 13 101 11 [3,5,0,1,0,0,7,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step251664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251665⟩, True.intro⟩, step251666⟩, step251667⟩, True.intro⟩, True.intro⟩, step251668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164540 : Forces 13 101 11 [3,5,0,1,0,0,7,0,10,9,4,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98475 : Forces 13 101 10 [3,5,0,1,0,0,7,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step164535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164536⟩, True.intro⟩, step164537⟩, step164538⟩, True.intro⟩, step164539⟩, step164540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48160 : Forces 13 101 9 [3,5,0,1,0,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98470⟩, True.intro⟩, step98471⟩, step98472⟩, True.intro⟩, step98473⟩, step98474⟩, step98475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21046 : Forces 13 101 8 [3,5,0,1,0,0,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48160
  decide +kernel

theorem step98476 : Forces 13 101 10 [3,5,0,1,0,0,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98477 : Forces 13 101 10 [3,5,9,1,0,0,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step98478 : Forces 13 101 10 [3,5,0,1,9,0,0,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step164541 : Forces 13 101 11 [3,5,0,1,0,9,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164542 : Forces 13 101 11 [3,5,10,1,0,9,0,7,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164543 : Forces 13 101 11 [3,5,0,1,10,9,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251669 : Forces 13 101 12 [3,5,0,1,0,9,10,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251670 : Forces 13 101 12 [3,5,11,1,0,9,10,7,0,0,4,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step251671 : Forces 13 101 12 [3,5,0,1,11,9,10,7,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step348073 : Forces 13 101 13 [3,5,0,1,0,9,10,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348074 : Forces 13 101 13 [3,5,12,1,0,9,10,7,11,0,4,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step348075 : Forces 13 101 13 [3,5,0,1,12,9,10,7,11,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step348076 : Forces 13 101 13 [3,5,0,1,0,9,10,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step251672 : Forces 13 101 12 [3,5,0,1,0,9,10,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step348073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348074⟩, True.intro⟩, step348075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251673 : Forces 13 101 12 [3,5,0,1,0,9,10,7,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164544 : Forces 13 101 11 [3,5,0,1,0,9,10,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step251669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251670⟩, True.intro⟩, step251671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251672⟩, step251673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251674 : Forces 13 101 12 [3,5,0,1,0,9,0,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251675 : Forces 13 101 12 [3,5,11,1,0,9,0,7,10,0,4,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step251676 : Forces 13 101 12 [3,5,0,1,11,9,0,7,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step348077 : Forces 13 101 13 [3,5,0,1,0,9,11,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348078 : Forces 13 101 13 [3,5,12,1,0,9,11,7,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step348079 : Forces 13 101 13 [3,5,0,1,12,9,11,7,10,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step348080 : Forces 13 101 13 [3,5,0,1,0,9,11,7,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step251677 : Forces 13 101 12 [3,5,0,1,0,9,11,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step348077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348078⟩, True.intro⟩, step348079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251678 : Forces 13 101 12 [3,5,0,1,0,9,0,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step164545 : Forces 13 101 11 [3,5,0,1,0,9,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step251674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251675⟩, True.intro⟩, step251676⟩, True.intro⟩, step251677⟩, True.intro⟩, True.intro⟩, step251678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251679 : Forces 13 101 12 [3,5,0,1,0,9,0,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251680 : Forces 13 101 12 [3,5,11,1,0,9,0,7,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step251681 : Forces 13 101 12 [3,5,0,1,11,9,0,7,0,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step348081 : Forces 13 101 13 [3,5,0,1,0,9,11,7,0,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348082 : Forces 13 101 13 [3,5,12,1,0,9,11,7,0,10,4,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step348083 : Forces 13 101 13 [3,5,0,1,12,9,11,7,0,10,4,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step348084 : Forces 13 101 13 [3,5,0,1,0,9,11,7,12,10,4,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step251682 : Forces 13 101 12 [3,5,0,1,0,9,11,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step348081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348082⟩, True.intro⟩, step348083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251683 : Forces 13 101 12 [3,5,0,1,0,9,0,7,11,10,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164546 : Forces 13 101 11 [3,5,0,1,0,9,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step251679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251680⟩, True.intro⟩, step251681⟩, True.intro⟩, step251682⟩, True.intro⟩, step251683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98479 : Forces 13 101 10 [3,5,0,1,0,9,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step164541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164542⟩, True.intro⟩, step164543⟩, True.intro⟩, step164544⟩, True.intro⟩, step164545⟩, step164546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164547 : Forces 13 101 11 [3,5,0,1,0,0,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164548 : Forces 13 101 11 [3,5,10,1,0,0,9,7,0,0,4,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step164549 : Forces 13 101 11 [3,5,0,1,10,0,9,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step251684 : Forces 13 101 12 [3,5,0,1,0,10,9,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251685 : Forces 13 101 12 [3,5,11,1,0,10,9,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step251686 : Forces 13 101 12 [3,5,0,1,11,10,9,7,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step348085 : Forces 13 101 13 [3,5,0,1,0,10,9,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348086 : Forces 13 101 13 [3,5,12,1,0,10,9,7,11,0,4,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step348087 : Forces 13 101 13 [3,5,0,1,12,10,9,7,11,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step348088 : Forces 13 101 13 [3,5,0,1,0,10,9,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step251687 : Forces 13 101 12 [3,5,0,1,0,10,9,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step348085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348086⟩, True.intro⟩, step348087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348089 : Forces 13 101 13 [3,5,0,1,0,10,9,7,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348090 : Forces 13 101 13 [3,5,12,1,0,10,9,7,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step348091 : Forces 13 101 13 [3,5,0,1,12,10,9,7,0,11,4,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step348092 : Forces 13 101 13 [3,5,0,1,0,10,9,7,12,11,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step251688 : Forces 13 101 12 [3,5,0,1,0,10,9,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step348089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348090⟩, True.intro⟩, step348091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164550 : Forces 13 101 11 [3,5,0,1,0,10,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step251684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251685⟩, True.intro⟩, step251686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251687⟩, step251688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251689 : Forces 13 101 12 [3,5,0,1,0,0,9,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251690 : Forces 13 101 12 [3,5,11,1,0,0,9,7,10,0,4,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step251691 : Forces 13 101 12 [3,5,0,1,11,0,9,7,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step348093 : Forces 13 101 13 [3,5,0,1,0,11,9,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348094 : Forces 13 101 13 [3,5,12,1,0,11,9,7,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step348095 : Forces 13 101 13 [3,5,0,1,12,11,9,7,10,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step348096 : Forces 13 101 13 [3,5,0,1,0,11,9,7,10,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step251692 : Forces 13 101 12 [3,5,0,1,0,11,9,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step348093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348094⟩, True.intro⟩, step348095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251693 : Forces 13 101 12 [3,5,0,1,0,0,9,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step164551 : Forces 13 101 11 [3,5,0,1,0,0,9,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step251689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251690⟩, True.intro⟩, step251691⟩, step251692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164552 : Forces 13 101 11 [3,5,0,1,0,0,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step98480 : Forces 13 101 10 [3,5,0,1,0,0,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step164547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164548⟩, True.intro⟩, step164549⟩, step164550⟩, True.intro⟩, True.intro⟩, step164551⟩, step164552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98481 : Forces 13 101 10 [3,5,0,1,0,0,0,7,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e39482c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step164553 : Forces 13 101 11 [3,5,0,1,0,0,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step164554 : Forces 13 101 11 [3,5,10,1,0,0,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step164555 : Forces 13 101 11 [3,5,0,1,10,0,0,7,0,9,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc989415447314398834518828c2),(527,p 0xc96941344731439882c518828c2),(526,p 0x25291e318c),(1579,p 0x1e318c)] ?_
  decide +kernel

theorem step251694 : Forces 13 101 12 [3,5,0,1,0,10,0,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251695 : Forces 13 101 12 [3,5,11,1,0,10,0,7,0,9,4,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step251696 : Forces 13 101 12 [3,5,0,1,11,10,0,7,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step348097 : Forces 13 101 13 [3,5,0,1,0,10,11,7,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348098 : Forces 13 101 13 [3,5,12,1,0,10,11,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348099 : Forces 13 101 13 [3,5,0,1,12,10,11,7,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348100 : Forces 13 101 13 [3,5,0,1,0,10,11,7,12,9,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step251697 : Forces 13 101 12 [3,5,0,1,0,10,11,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step348097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348098⟩, True.intro⟩, step348099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251698 : Forces 13 101 12 [3,5,0,1,0,10,0,7,11,9,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164556 : Forces 13 101 11 [3,5,0,1,0,10,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step251694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251695⟩, True.intro⟩, step251696⟩, True.intro⟩, step251697⟩, True.intro⟩, step251698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251699 : Forces 13 101 12 [3,5,0,1,0,0,10,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251700 : Forces 13 101 12 [3,5,11,1,0,0,10,7,0,9,4,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step251701 : Forces 13 101 12 [3,5,0,1,11,0,10,7,0,9,4,2] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step348101 : Forces 13 101 13 [3,5,0,1,0,11,10,7,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348102 : Forces 13 101 13 [3,5,12,1,0,11,10,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348103 : Forces 13 101 13 [3,5,0,1,12,11,10,7,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348104 : Forces 13 101 13 [3,5,0,1,0,11,10,7,12,9,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step251702 : Forces 13 101 12 [3,5,0,1,0,11,10,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step348101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348102⟩, True.intro⟩, step348103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251703 : Forces 13 101 12 [3,5,0,1,0,0,10,7,11,9,4,2] [] Required := by
  refine priced 9999 [(370,p 0x9a641482c518828c2),(247,p 0x9a239482c518828c2),(741,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step164557 : Forces 13 101 11 [3,5,0,1,0,0,10,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step251699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251700⟩, True.intro⟩, step251701⟩, step251702⟩, True.intro⟩, True.intro⟩, step251703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164558 : Forces 13 101 11 [3,5,0,1,0,0,0,7,10,9,4,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step98482 : Forces 13 101 10 [3,5,0,1,0,0,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step164553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164554⟩, True.intro⟩, step164555⟩, step164556⟩, step164557⟩, True.intro⟩, step164558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48161 : Forces 13 101 9 [3,5,0,1,0,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step98476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98477⟩, True.intro⟩, step98478⟩, step98479⟩, step98480⟩, True.intro⟩, step98481⟩, step98482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21047 : Forces 13 101 8 [3,5,0,1,0,0,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48161
  decide +kernel

theorem step21048 : Forces 13 101 8 [3,5,0,1,0,0,0,0,7,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba699e39482c518820c2)] ?_
  decide +kernel

end Pure13L101
