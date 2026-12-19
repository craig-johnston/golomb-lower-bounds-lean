import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4691 : Forces 13 101 7 [1,0,0,2,0,4,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step56143 : Forces 13 101 10 [1,6,0,2,0,4,0,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56144 : Forces 13 101 10 [1,6,9,2,0,4,0,0,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step56145 : Forces 13 101 10 [1,6,0,2,9,4,0,0,0,0,5,3] [] Required := by
  refine priced 40 [(2,p 0x32cb2a92730839441c834618830c2),(1,p 0x32cae990730739439c82c518828c2),(1,p 0x32ca6890730739439c82c418820c2),(1,p 0x2e9a239ce),(4,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step108053 : Forces 13 101 11 [1,6,0,2,0,4,9,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108054 : Forces 13 101 11 [1,6,10,2,0,4,9,0,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step108055 : Forces 13 101 11 [1,6,0,2,10,4,9,0,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step174461 : Forces 13 101 12 [1,6,0,2,0,4,9,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174462 : Forces 13 101 12 [1,6,11,2,0,4,9,10,0,0,5,3] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step174463 : Forces 13 101 12 [1,6,0,2,11,4,9,10,0,0,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step262621 : Forces 13 101 13 [1,6,0,2,0,4,9,10,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262622 : Forces 13 101 13 [1,6,12,2,0,4,9,10,11,0,5,3] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step262623 : Forces 13 101 13 [1,6,0,2,12,4,9,10,11,0,5,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step262624 : Forces 13 101 13 [1,6,0,2,0,4,9,10,11,12,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174464 : Forces 13 101 12 [1,6,0,2,0,4,9,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step262621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262622⟩, True.intro⟩, step262623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174465 : Forces 13 101 12 [1,6,0,2,0,4,9,10,0,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step108056 : Forces 13 101 11 [1,6,0,2,0,4,9,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step174461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174462⟩, True.intro⟩, step174463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174464⟩, step174465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108057 : Forces 13 101 11 [1,6,0,2,0,4,9,0,10,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174466 : Forces 13 101 12 [1,6,0,2,0,4,9,0,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174467 : Forces 13 101 12 [1,6,11,2,0,4,9,0,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step174468 : Forces 13 101 12 [1,6,0,2,11,4,9,0,0,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step262625 : Forces 13 101 13 [1,6,0,2,0,4,9,11,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262626 : Forces 13 101 13 [1,6,12,2,0,4,9,11,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step262627 : Forces 13 101 13 [1,6,0,2,12,4,9,11,0,10,5,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262628 : Forces 13 101 13 [1,6,0,2,0,4,9,11,12,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step174469 : Forces 13 101 12 [1,6,0,2,0,4,9,11,0,10,5,3] [] Required := by
  refine splitGap ?_ step262625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262626⟩, True.intro⟩, step262627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174470 : Forces 13 101 12 [1,6,0,2,0,4,9,0,11,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step108058 : Forces 13 101 11 [1,6,0,2,0,4,9,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step174466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174467⟩, True.intro⟩, step174468⟩, True.intro⟩, True.intro⟩, step174469⟩, step174470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56146 : Forces 13 101 10 [1,6,0,2,0,4,9,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step108053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108054⟩, True.intro⟩, step108055⟩, True.intro⟩, True.intro⟩, step108056⟩, step108057⟩, step108058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108059 : Forces 13 101 11 [1,6,0,2,0,4,0,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108060 : Forces 13 101 11 [1,6,10,2,0,4,0,9,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step108061 : Forces 13 101 11 [1,6,0,2,10,4,0,9,0,0,5,3] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step174471 : Forces 13 101 12 [1,6,0,2,0,4,10,9,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174472 : Forces 13 101 12 [1,6,11,2,0,4,10,9,0,0,5,3] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step174473 : Forces 13 101 12 [1,6,0,2,11,4,10,9,0,0,5,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step262629 : Forces 13 101 13 [1,6,0,2,0,4,10,9,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262630 : Forces 13 101 13 [1,6,12,2,0,4,10,9,11,0,5,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step262631 : Forces 13 101 13 [1,6,0,2,12,4,10,9,11,0,5,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step262632 : Forces 13 101 13 [1,6,0,2,0,4,10,9,11,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step174474 : Forces 13 101 12 [1,6,0,2,0,4,10,9,11,0,5,3] [] Required := by
  refine splitGap ?_ step262629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262630⟩, True.intro⟩, step262631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174475 : Forces 13 101 12 [1,6,0,2,0,4,10,9,0,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step108062 : Forces 13 101 11 [1,6,0,2,0,4,10,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step174471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174472⟩, True.intro⟩, step174473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174474⟩, step174475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174476 : Forces 13 101 12 [1,6,0,2,0,4,0,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174477 : Forces 13 101 12 [1,6,11,2,0,4,0,9,10,0,5,3] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step174478 : Forces 13 101 12 [1,6,0,2,11,4,0,9,10,0,5,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step262633 : Forces 13 101 13 [1,6,0,2,0,4,11,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262634 : Forces 13 101 13 [1,6,12,2,0,4,11,9,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step262635 : Forces 13 101 13 [1,6,0,2,12,4,11,9,10,0,5,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step262636 : Forces 13 101 13 [1,6,0,2,0,4,11,9,10,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step174479 : Forces 13 101 12 [1,6,0,2,0,4,11,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step262633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262634⟩, True.intro⟩, step262635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174480 : Forces 13 101 12 [1,6,0,2,0,4,0,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108063 : Forces 13 101 11 [1,6,0,2,0,4,0,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step174476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174477⟩, True.intro⟩, step174478⟩, True.intro⟩, step174479⟩, True.intro⟩, True.intro⟩, step174480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174481 : Forces 13 101 12 [1,6,0,2,0,4,0,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174482 : Forces 13 101 12 [1,6,11,2,0,4,0,9,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step174483 : Forces 13 101 12 [1,6,0,2,11,4,0,9,0,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step174484 : Forces 13 101 12 [1,6,0,2,0,4,11,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step262637 : Forces 13 101 13 [1,6,0,2,0,4,0,9,11,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262638 : Forces 13 101 13 [1,6,12,2,0,4,0,9,11,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step262639 : Forces 13 101 13 [1,6,0,2,12,4,0,9,11,10,5,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262640 : Forces 13 101 13 [1,6,0,2,0,4,12,9,11,10,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174485 : Forces 13 101 12 [1,6,0,2,0,4,0,9,11,10,5,3] [] Required := by
  refine splitGap ?_ step262637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262638⟩, True.intro⟩, step262639⟩, True.intro⟩, step262640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108064 : Forces 13 101 11 [1,6,0,2,0,4,0,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step174481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174482⟩, True.intro⟩, step174483⟩, True.intro⟩, step174484⟩, True.intro⟩, step174485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56147 : Forces 13 101 10 [1,6,0,2,0,4,0,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step108059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108060⟩, True.intro⟩, step108061⟩, True.intro⟩, step108062⟩, True.intro⟩, step108063⟩, step108064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108065 : Forces 13 101 11 [1,6,0,2,0,4,0,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108066 : Forces 13 101 11 [1,6,10,2,0,4,0,0,9,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step108067 : Forces 13 101 11 [1,6,0,2,10,4,0,0,9,0,5,3] [] Required := by
  refine priced 9998 [(833,p 0x19314932992730839441c834618830c2),(834,p 0xb52889e39cc)] ?_
  decide +kernel

theorem step108068 : Forces 13 101 11 [1,6,0,2,0,4,10,0,9,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174486 : Forces 13 101 12 [1,6,0,2,0,4,0,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174487 : Forces 13 101 12 [1,6,11,2,0,4,0,10,9,0,5,3] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step174488 : Forces 13 101 12 [1,6,0,2,11,4,0,10,9,0,5,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step262641 : Forces 13 101 13 [1,6,0,2,0,4,11,10,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262642 : Forces 13 101 13 [1,6,12,2,0,4,11,10,9,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step262643 : Forces 13 101 13 [1,6,0,2,12,4,11,10,9,0,5,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step262644 : Forces 13 101 13 [1,6,0,2,0,4,11,10,9,12,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174489 : Forces 13 101 12 [1,6,0,2,0,4,11,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step262641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262642⟩, True.intro⟩, step262643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174490 : Forces 13 101 12 [1,6,0,2,0,4,0,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108069 : Forces 13 101 11 [1,6,0,2,0,4,0,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step174486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174487⟩, True.intro⟩, step174488⟩, True.intro⟩, step174489⟩, True.intro⟩, True.intro⟩, step174490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174491 : Forces 13 101 12 [1,6,0,2,0,4,0,0,9,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174492 : Forces 13 101 12 [1,6,11,2,0,4,0,0,9,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step174493 : Forces 13 101 12 [1,6,0,2,11,4,0,0,9,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step174494 : Forces 13 101 12 [1,6,0,2,0,4,11,0,9,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step262645 : Forces 13 101 13 [1,6,0,2,0,4,0,11,9,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262646 : Forces 13 101 13 [1,6,12,2,0,4,0,11,9,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step262647 : Forces 13 101 13 [1,6,0,2,12,4,0,11,9,10,5,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step262648 : Forces 13 101 13 [1,6,0,2,0,4,12,11,9,10,5,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step174495 : Forces 13 101 12 [1,6,0,2,0,4,0,11,9,10,5,3] [] Required := by
  refine splitGap ?_ step262645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262646⟩, True.intro⟩, step262647⟩, True.intro⟩, step262648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108070 : Forces 13 101 11 [1,6,0,2,0,4,0,0,9,10,5,3] [] Required := by
  refine splitGap ?_ step174491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174492⟩, True.intro⟩, step174493⟩, True.intro⟩, step174494⟩, step174495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56148 : Forces 13 101 10 [1,6,0,2,0,4,0,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step108065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108066⟩, True.intro⟩, step108067⟩, True.intro⟩, step108068⟩, step108069⟩, True.intro⟩, step108070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108071 : Forces 13 101 11 [1,6,0,2,0,4,0,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108072 : Forces 13 101 11 [1,6,10,2,0,4,0,0,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step108073 : Forces 13 101 11 [1,6,0,2,10,4,0,0,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step108074 : Forces 13 101 11 [1,6,0,2,0,4,10,0,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step174496 : Forces 13 101 12 [1,6,0,2,0,4,0,10,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174497 : Forces 13 101 12 [1,6,11,2,0,4,0,10,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step174498 : Forces 13 101 12 [1,6,0,2,11,4,0,10,0,9,5,3] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step262649 : Forces 13 101 13 [1,6,0,2,0,4,11,10,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262650 : Forces 13 101 13 [1,6,12,2,0,4,11,10,0,9,5,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step262651 : Forces 13 101 13 [1,6,0,2,12,4,11,10,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262652 : Forces 13 101 13 [1,6,0,2,0,4,11,10,12,9,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174499 : Forces 13 101 12 [1,6,0,2,0,4,11,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step262649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262650⟩, True.intro⟩, step262651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262653 : Forces 13 101 13 [1,6,0,2,0,4,0,10,11,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262654 : Forces 13 101 13 [1,6,12,2,0,4,0,10,11,9,5,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step262655 : Forces 13 101 13 [1,6,0,2,12,4,0,10,11,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262656 : Forces 13 101 13 [1,6,0,2,0,4,12,10,11,9,5,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174500 : Forces 13 101 12 [1,6,0,2,0,4,0,10,11,9,5,3] [] Required := by
  refine splitGap ?_ step262653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262654⟩, True.intro⟩, step262655⟩, True.intro⟩, step262656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108075 : Forces 13 101 11 [1,6,0,2,0,4,0,10,0,9,5,3] [] Required := by
  refine splitGap ?_ step174496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174497⟩, True.intro⟩, step174498⟩, True.intro⟩, step174499⟩, True.intro⟩, step174500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174501 : Forces 13 101 12 [1,6,0,2,0,4,0,0,10,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174502 : Forces 13 101 12 [1,6,11,2,0,4,0,0,10,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step174503 : Forces 13 101 12 [1,6,0,2,11,4,0,0,10,9,5,3] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step174504 : Forces 13 101 12 [1,6,0,2,0,4,11,0,10,9,5,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step262657 : Forces 13 101 13 [1,6,0,2,0,4,0,11,10,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262658 : Forces 13 101 13 [1,6,12,2,0,4,0,11,10,9,5,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step262659 : Forces 13 101 13 [1,6,0,2,12,4,0,11,10,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262660 : Forces 13 101 13 [1,6,0,2,0,4,12,11,10,9,5,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step174505 : Forces 13 101 12 [1,6,0,2,0,4,0,11,10,9,5,3] [] Required := by
  refine splitGap ?_ step262657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262658⟩, True.intro⟩, step262659⟩, True.intro⟩, step262660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108076 : Forces 13 101 11 [1,6,0,2,0,4,0,0,10,9,5,3] [] Required := by
  refine splitGap ?_ step174501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174502⟩, True.intro⟩, step174503⟩, True.intro⟩, step174504⟩, step174505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56149 : Forces 13 101 10 [1,6,0,2,0,4,0,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step108071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108072⟩, True.intro⟩, step108073⟩, True.intro⟩, step108074⟩, step108075⟩, step108076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25381 : Forces 13 101 9 [1,6,0,2,0,4,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step56143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56144⟩, True.intro⟩, step56145⟩, True.intro⟩, step56146⟩, step56147⟩, step56148⟩, step56149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11464 : Forces 13 101 8 [1,6,0,2,0,4,0,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25381
  decide +kernel

theorem step4692 : Forces 13 101 7 [1,6,0,2,0,4,0,0,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step11464
  decide +kernel

theorem step4693 : Forces 13 101 7 [1,0,6,2,0,4,0,0,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step4694 : Forces 13 101 7 [1,0,0,2,6,4,0,0,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step4695 : Forces 13 101 7 [1,0,0,2,0,4,6,0,0,0,5,3] [] Required := by
  refine priced 10000 [(79,p 0x65964c41c5a0c44829079a3082),(715,p 0x65954941c4a0c3c72905922082),(476,p 0x6574c941c420c3c72904922082),(159,p 0x6574c841c420c3c72904922082),(79,p 0xca6890838841848a1082),(476,p 0x529421080a1082)] ?_
  decide +kernel

theorem step11465 : Forces 13 101 8 [1,0,0,2,0,4,0,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step11466 : Forces 13 101 8 [1,7,0,2,0,4,0,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11467 : Forces 13 101 8 [1,0,7,2,0,4,0,6,0,0,5,3] [] Required := by
  refine priced 100 [(1,p 0x32c98941930e622414820a31a3082),(9,p 0x32c94941324e61a314818a3122082),(6,p 0x32992941120e61a314814a3122082),(4,p 0xa52839ce)] ?_
  decide +kernel

theorem step11468 : Forces 13 101 8 [1,0,0,2,7,4,0,6,0,0,5,3] [] Required := by
  refine priced 10001 [(250,p 0x32c98941324e610728839079a3082),(750,p 0x32c98941324e61072873905962882),(167,p 0x18a5111ce60a1082)] ?_
  decide +kernel

theorem step11469 : Forces 13 101 8 [1,0,0,2,0,4,7,6,0,0,5,3] [] Required := by
  refine priced 9998 [(294,p 0x32c98940c49c624c4c929089e3882),(147,p 0x32c98940a49c4a4c4482906922082),(441,p 0x32b94940949c4a4c3c72904922082),(1471,p 0xa52838a1082)] ?_
  decide +kernel

theorem step11470 : Forces 13 101 8 [1,0,0,2,0,4,0,6,7,0,5,3] [] Required := by
  refine priced 10004 [(117,p 0x32629231483261cc4c929089e3882),(13,p 0x32629231483261cc4482906962882),(325,p 0x32629231482a49cc4482906962882),(13,p 0x32629231482a49cc4482906922082),(571,p 0x3262922d482649cc3462906922082),(13,p 0x3262922d482649cc3462904922082)] ?_
  decide +kernel

theorem step56150 : Forces 13 101 10 [1,0,0,2,0,4,0,6,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step174506 : Forces 13 101 12 [1,9,0,2,0,4,0,6,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174507 : Forces 13 101 12 [1,9,11,2,0,4,0,6,0,7,5,3] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step174508 : Forces 13 101 12 [1,9,0,2,11,4,0,6,0,7,5,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step174509 : Forces 13 101 12 [1,9,0,2,0,4,11,6,0,7,5,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step174510 : Forces 13 101 12 [1,9,0,2,0,4,0,6,11,7,5,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108077 : Forces 13 101 11 [1,9,0,2,0,4,0,6,0,7,5,3] [] Required := by
  refine splitGap ?_ step174506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174507⟩, True.intro⟩, step174508⟩, True.intro⟩, step174509⟩, True.intro⟩, step174510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56151 : Forces 13 101 10 [1,9,0,2,0,4,0,6,0,7,5,3] [] Required := by
  refine advance 0 2 ?_ step108077
  decide +kernel

theorem step56152 : Forces 13 101 10 [1,0,9,2,0,4,0,6,0,7,5,3] [] Required := by
  refine priced 10003 [(333,p 0xc98941524e61e394818a3122082),(334,p 0xc98941324e61e314818a3122082),(1000,p 0xa92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step56153 : Forces 13 101 10 [1,0,0,2,9,4,0,6,0,7,5,3] [] Required := by
  refine collision 3 6 9 12 15 ?_
  decide +kernel

theorem step56154 : Forces 13 101 10 [1,0,0,2,0,4,9,6,0,7,5,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step56155 : Forces 13 101 10 [1,0,0,2,0,4,0,6,9,7,5,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step25382 : Forces 13 101 9 [1,0,0,2,0,4,0,6,0,7,5,3] [] Required := by
  refine splitGap ?_ step56150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56151⟩, step56152⟩, True.intro⟩, step56153⟩, True.intro⟩, step56154⟩, True.intro⟩, step56155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11471 : Forces 13 101 8 [1,0,0,2,0,4,0,6,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step25382
  decide +kernel

theorem step4696 : Forces 13 101 7 [1,0,0,2,0,4,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step11465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11466⟩, step11467⟩, True.intro⟩, step11468⟩, True.intro⟩, step11469⟩, True.intro⟩, step11470⟩, step11471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4697 : Forces 13 101 7 [1,0,0,2,0,4,0,0,6,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step11472 : Forces 13 101 8 [1,0,0,2,0,4,0,0,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step11473 : Forces 13 101 8 [1,7,0,2,0,4,0,0,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11474 : Forces 13 101 8 [1,0,7,2,0,4,0,0,0,6,5,3] [] Required := by
  refine priced 10003 [(556,p 0x1955320e61e394818a3122082),(555,p 0xca6990730f18a4122082),(556,p 0xca6890730f18a4122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step11475 : Forces 13 101 8 [1,0,0,2,7,4,0,0,0,6,5,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step11476 : Forces 13 101 8 [1,0,0,2,0,4,7,0,0,6,5,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step56156 : Forces 13 101 10 [1,0,0,2,0,4,0,7,0,6,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step262661 : Forces 13 101 13 [1,9,0,2,0,4,0,7,0,6,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262662 : Forces 13 101 13 [1,9,12,2,0,4,0,7,0,6,5,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262663 : Forces 13 101 13 [1,9,0,2,12,4,0,7,0,6,5,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353196 : Forces 13 101 14 [1,9,0,2,0,4,12,7,0,6,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353197 : Forces 13 101 14 [1,9,13,2,0,4,12,7,0,6,5,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step353198 : Forces 13 101 14 [1,9,0,2,13,4,12,7,0,6,5,3] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step353199 : Forces 13 101 14 [1,9,0,2,0,4,12,7,13,6,5,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step262664 : Forces 13 101 13 [1,9,0,2,0,4,12,7,0,6,5,3] [] Required := by
  refine splitGap ?_ step353196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353197⟩, True.intro⟩, step353198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262665 : Forces 13 101 13 [1,9,0,2,0,4,0,7,12,6,5,3] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step174511 : Forces 13 101 12 [1,9,0,2,0,4,0,7,0,6,5,3] [] Required := by
  refine splitGap ?_ step262661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262662⟩, True.intro⟩, step262663⟩, True.intro⟩, step262664⟩, True.intro⟩, step262665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108078 : Forces 13 101 11 [1,9,0,2,0,4,0,7,0,6,5,3] [] Required := by
  refine advance 9 11 ?_ step174511
  decide +kernel

theorem step56157 : Forces 13 101 10 [1,9,0,2,0,4,0,7,0,6,5,3] [] Required := by
  refine advance 0 2 ?_ step108078
  decide +kernel

theorem step56158 : Forces 13 101 10 [1,0,9,2,0,4,0,7,0,6,5,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step56159 : Forces 13 101 10 [1,0,0,2,9,4,0,7,0,6,5,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step56160 : Forces 13 101 10 [1,0,0,2,0,4,9,7,0,6,5,3] [] Required := by
  refine priced 9998 [(612,p 0xc98940c49c624c44829079a3082),(204,p 0x4a5234629048a1082),(817,p 0x48a1082)] ?_
  decide +kernel

theorem step56161 : Forces 13 101 10 [1,0,0,2,0,4,0,7,9,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step25383 : Forces 13 101 9 [1,0,0,2,0,4,0,7,0,6,5,3] [] Required := by
  refine splitGap ?_ step56156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56157⟩, step56158⟩, True.intro⟩, step56159⟩, True.intro⟩, step56160⟩, True.intro⟩, step56161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11477 : Forces 13 101 8 [1,0,0,2,0,4,0,7,0,6,5,3] [] Required := by
  refine advance 10 12 ?_ step25383
  decide +kernel

theorem step11478 : Forces 13 101 8 [1,0,0,2,0,4,0,0,7,6,5,3] [] Required := by
  refine priced 10001 [(172,p 0xcaa49cc4482906922082),(518,p 0xca641cc3c72906922082),(689,p 0x9a641cc3c62904922082),(173,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step4698 : Forces 13 101 7 [1,0,0,2,0,4,0,0,0,6,5,3] [] Required := by
  refine splitGap ?_ step11472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11473⟩, step11474⟩, True.intro⟩, step11475⟩, True.intro⟩, step11476⟩, step11477⟩, step11478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1684 : Forces 13 101 6 [1,0,0,2,0,4,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step4691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4692⟩, step4693⟩, True.intro⟩, step4694⟩, True.intro⟩, step4695⟩, step4696⟩, step4697⟩, step4698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1685 : Forces 13 101 6 [1,0,0,2,0,0,4,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c9283934472905962882),(1,p 0x32cb299283913c62904922082),(1,p 0x32ca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
