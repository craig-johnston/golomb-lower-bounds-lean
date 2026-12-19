import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97652 : Forces 13 101 10 [4,1,0,7,0,0,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step97653 : Forces 13 101 10 [4,1,9,7,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(411,p 0x32c9894154d118a40c51852882942),(222,p 0x32c9894134d118a40c51852882942),(126,p 0x32c96941345118a40a51852882942),(159,p 0x32b94941345114a40a51852882942),(601,p 0x194c94a08a2314a),(32,p 0x194c94a089a294a),(31,p 0x5494a489a294a)] ?_
  decide +kernel

theorem step163548 : Forces 13 101 11 [4,1,0,7,9,0,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step163549 : Forces 13 101 11 [4,1,10,7,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step163550 : Forces 13 101 11 [4,1,0,7,9,10,0,3,0,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step250525 : Forces 13 101 12 [4,1,0,7,9,0,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250526 : Forces 13 101 12 [4,1,11,7,9,0,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step250527 : Forces 13 101 12 [4,1,0,7,9,11,10,3,0,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940a49c4a4c34618830c2),(1,p 0x32c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step250528 : Forces 13 101 12 [4,1,0,7,9,0,10,3,11,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step347414 : Forces 13 101 13 [4,1,0,7,9,0,10,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347415 : Forces 13 101 13 [4,1,12,7,9,0,10,3,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step347416 : Forces 13 101 13 [4,1,0,7,9,12,10,3,0,11,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step347417 : Forces 13 101 13 [4,1,0,7,9,0,10,3,12,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step250529 : Forces 13 101 12 [4,1,0,7,9,0,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step347414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347415⟩, True.intro⟩, True.intro⟩, step347416⟩, True.intro⟩, True.intro⟩, step347417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163551 : Forces 13 101 11 [4,1,0,7,9,0,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250526⟩, True.intro⟩, True.intro⟩, step250527⟩, True.intro⟩, True.intro⟩, step250528⟩, step250529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163552 : Forces 13 101 11 [4,1,0,7,9,0,0,3,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step163553 : Forces 13 101 11 [4,1,0,7,9,0,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step97654 : Forces 13 101 10 [4,1,0,7,9,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163549⟩, True.intro⟩, True.intro⟩, step163550⟩, step163551⟩, True.intro⟩, step163552⟩, step163553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163554 : Forces 13 101 11 [4,1,0,7,0,9,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163555 : Forces 13 101 11 [4,1,10,7,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163556 : Forces 13 101 11 [4,1,0,7,10,9,0,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step250530 : Forces 13 101 12 [4,1,0,7,0,9,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250531 : Forces 13 101 12 [4,1,11,7,0,9,10,3,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step250532 : Forces 13 101 12 [4,1,0,7,11,9,10,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step347418 : Forces 13 101 13 [4,1,0,7,0,9,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347419 : Forces 13 101 13 [4,1,12,7,0,9,10,3,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step347420 : Forces 13 101 13 [4,1,0,7,12,9,10,3,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step347421 : Forces 13 101 13 [4,1,0,7,0,9,10,3,11,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250533 : Forces 13 101 12 [4,1,0,7,0,9,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step347418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347419⟩, True.intro⟩, step347420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250534 : Forces 13 101 12 [4,1,0,7,0,9,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163557 : Forces 13 101 11 [4,1,0,7,0,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250531⟩, True.intro⟩, step250532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250533⟩, step250534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250535 : Forces 13 101 12 [4,1,0,7,0,9,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250536 : Forces 13 101 12 [4,1,11,7,0,9,0,3,10,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xc98a48c52099273111ca40c51862883142),(4,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step250537 : Forces 13 101 12 [4,1,0,7,11,9,0,3,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step250538 : Forces 13 101 12 [4,1,0,7,0,9,11,3,10,0,6,2] [] Required := by
  refine priced 10005 [(109,p 0x64c5246290294722414834618828c2),(761,p 0x64c524629029472239482c518828c2),(326,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step250539 : Forces 13 101 12 [4,1,0,7,0,9,0,3,10,11,6,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163558 : Forces 13 101 11 [4,1,0,7,0,9,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step250535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250536⟩, True.intro⟩, step250537⟩, True.intro⟩, step250538⟩, True.intro⟩, True.intro⟩, step250539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250540 : Forces 13 101 12 [4,1,0,7,0,9,0,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250541 : Forces 13 101 12 [4,1,11,7,0,9,0,3,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step250542 : Forces 13 101 12 [4,1,0,7,11,9,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step347422 : Forces 13 101 13 [4,1,0,7,0,9,11,3,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347423 : Forces 13 101 13 [4,1,12,7,0,9,11,3,0,10,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step403014 : Forces 13 101 14 [4,1,0,7,12,9,11,3,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403015 : Forces 13 101 14 [4,1,13,7,12,9,11,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step403016 : Forces 13 101 14 [4,1,0,7,12,9,11,3,13,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step347424 : Forces 13 101 13 [4,1,0,7,12,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step403014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347425 : Forces 13 101 13 [4,1,0,7,0,9,11,3,12,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250543 : Forces 13 101 12 [4,1,0,7,0,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step347422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347423⟩, True.intro⟩, step347424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250544 : Forces 13 101 12 [4,1,0,7,0,9,0,3,11,10,6,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163559 : Forces 13 101 11 [4,1,0,7,0,9,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step250540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250541⟩, True.intro⟩, step250542⟩, True.intro⟩, step250543⟩, True.intro⟩, step250544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97655 : Forces 13 101 10 [4,1,0,7,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163555⟩, True.intro⟩, step163556⟩, True.intro⟩, step163557⟩, True.intro⟩, step163558⟩, step163559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163560 : Forces 13 101 11 [4,1,0,7,0,0,9,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163561 : Forces 13 101 11 [4,1,10,7,0,0,9,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step250545 : Forces 13 101 12 [4,1,0,7,10,0,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250546 : Forces 13 101 12 [4,1,11,7,10,0,9,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250547 : Forces 13 101 12 [4,1,0,7,10,11,9,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250548 : Forces 13 101 12 [4,1,0,7,10,0,9,3,11,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step250549 : Forces 13 101 12 [4,1,0,7,10,0,9,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163562 : Forces 13 101 11 [4,1,0,7,10,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250546⟩, True.intro⟩, True.intro⟩, step250547⟩, True.intro⟩, True.intro⟩, step250548⟩, step250549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250550 : Forces 13 101 12 [4,1,0,7,0,10,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250551 : Forces 13 101 12 [4,1,11,7,0,10,9,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250552 : Forces 13 101 12 [4,1,0,7,11,10,9,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250553 : Forces 13 101 12 [4,1,0,7,0,10,9,3,11,0,6,2] [] Required := by
  refine priced 10005 [(109,p 0x64c5246290294722414834618828c2),(761,p 0x64c524629029472239482c518828c2),(326,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step250554 : Forces 13 101 12 [4,1,0,7,0,10,9,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163563 : Forces 13 101 11 [4,1,0,7,0,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250551⟩, True.intro⟩, step250552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250553⟩, step250554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163564 : Forces 13 101 11 [4,1,0,7,0,0,9,3,10,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step250555 : Forces 13 101 12 [4,1,0,7,0,0,9,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250556 : Forces 13 101 12 [4,1,11,7,0,0,9,3,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step250557 : Forces 13 101 12 [4,1,0,7,11,0,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step403017 : Forces 13 101 14 [4,1,0,7,0,11,9,3,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403018 : Forces 13 101 14 [4,1,13,7,0,11,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step403019 : Forces 13 101 14 [4,1,0,7,13,11,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step403020 : Forces 13 101 14 [4,1,0,7,0,11,9,3,13,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step347426 : Forces 13 101 13 [4,1,0,7,0,11,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step403017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403018⟩, True.intro⟩, step403019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250558 : Forces 13 101 12 [4,1,0,7,0,11,9,3,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step347426
  decide +kernel

theorem step250559 : Forces 13 101 12 [4,1,0,7,0,0,9,3,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163565 : Forces 13 101 11 [4,1,0,7,0,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step250555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250556⟩, True.intro⟩, step250557⟩, step250558⟩, True.intro⟩, True.intro⟩, step250559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97656 : Forces 13 101 10 [4,1,0,7,0,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163561⟩, True.intro⟩, step163562⟩, step163563⟩, True.intro⟩, True.intro⟩, step163564⟩, step163565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97657 : Forces 13 101 10 [4,1,0,7,0,0,0,3,9,0,6,2] [] Required := by
  refine priced 51 [(2,p 0x32629231482a9a239482c518828c2),(1,p 0x3262923148269a239482c518828c2),(2,p 0x3262923148269a231482c518828c2),(1,p 0x1929492689a294824418820c2)] ?_
  decide +kernel

theorem step163566 : Forces 13 101 11 [4,1,0,7,0,0,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step163567 : Forces 13 101 11 [4,1,10,7,0,0,0,3,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step163568 : Forces 13 101 11 [4,1,0,7,10,0,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step250560 : Forces 13 101 12 [4,1,0,7,0,10,0,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250561 : Forces 13 101 12 [4,1,11,7,0,10,0,3,0,9,6,2] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0992731118a40c51862883142),(667,p 0xa92941120e61a2948),(667,p 0x2a4a50447398314a),(1333,p 0x264a503c7398314a)] ?_
  decide +kernel

theorem step347427 : Forces 13 101 13 [4,1,0,7,11,10,0,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347428 : Forces 13 101 13 [4,1,12,7,11,10,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347429 : Forces 13 101 13 [4,1,0,7,11,10,12,3,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step347430 : Forces 13 101 13 [4,1,0,7,11,10,0,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250562 : Forces 13 101 12 [4,1,0,7,11,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347429⟩, True.intro⟩, step347430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347431 : Forces 13 101 13 [4,1,0,7,0,10,11,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347432 : Forces 13 101 13 [4,1,12,7,0,10,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step403021 : Forces 13 101 14 [4,1,0,7,12,10,11,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403022 : Forces 13 101 14 [4,1,13,7,12,10,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step403023 : Forces 13 101 14 [4,1,0,7,12,10,11,3,13,9,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step347433 : Forces 13 101 13 [4,1,0,7,12,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step403021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347434 : Forces 13 101 13 [4,1,0,7,0,10,11,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250563 : Forces 13 101 12 [4,1,0,7,0,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347432⟩, True.intro⟩, step347433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250564 : Forces 13 101 12 [4,1,0,7,0,10,0,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163569 : Forces 13 101 11 [4,1,0,7,0,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step250560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250561⟩, True.intro⟩, step250562⟩, True.intro⟩, step250563⟩, True.intro⟩, step250564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250565 : Forces 13 101 12 [4,1,0,7,0,0,10,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250566 : Forces 13 101 12 [4,1,11,7,0,0,10,3,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step347435 : Forces 13 101 13 [4,1,0,7,11,0,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347436 : Forces 13 101 13 [4,1,12,7,11,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step431668 : Forces 13 101 15 [4,1,0,7,11,12,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431669 : Forces 13 101 15 [4,1,14,7,11,12,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431670 : Forces 13 101 15 [4,1,0,7,11,12,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step403024 : Forces 13 101 14 [4,1,0,7,11,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step431668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347437 : Forces 13 101 13 [4,1,0,7,11,12,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step403024
  decide +kernel

theorem step347438 : Forces 13 101 13 [4,1,0,7,11,0,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250567 : Forces 13 101 12 [4,1,0,7,11,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347436⟩, True.intro⟩, True.intro⟩, step347437⟩, True.intro⟩, True.intro⟩, step347438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347439 : Forces 13 101 13 [4,1,0,7,0,11,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347440 : Forces 13 101 13 [4,1,12,7,0,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step431671 : Forces 13 101 15 [4,1,0,7,12,11,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431672 : Forces 13 101 15 [4,1,14,7,12,11,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431673 : Forces 13 101 15 [4,1,0,7,12,11,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step403025 : Forces 13 101 14 [4,1,0,7,12,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step431671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347441 : Forces 13 101 13 [4,1,0,7,12,11,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step403025
  decide +kernel

theorem step347442 : Forces 13 101 13 [4,1,0,7,0,11,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250568 : Forces 13 101 12 [4,1,0,7,0,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347440⟩, True.intro⟩, step347441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250569 : Forces 13 101 12 [4,1,0,7,0,0,10,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163570 : Forces 13 101 11 [4,1,0,7,0,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step250565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250566⟩, True.intro⟩, step250567⟩, step250568⟩, True.intro⟩, True.intro⟩, step250569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163571 : Forces 13 101 11 [4,1,0,7,0,0,0,3,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step97658 : Forces 13 101 10 [4,1,0,7,0,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step163566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163567⟩, True.intro⟩, step163568⟩, step163569⟩, step163570⟩, True.intro⟩, step163571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47694 : Forces 13 101 9 [4,1,0,7,0,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step97652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97653⟩, True.intro⟩, step97654⟩, step97655⟩, step97656⟩, True.intro⟩, step97657⟩, step97658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20803 : Forces 13 101 8 [4,1,0,7,0,0,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47694
  decide +kernel

end Pure13L101
