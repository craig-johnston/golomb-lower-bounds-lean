import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20761 : Forces 13 101 8 [4,1,0,6,0,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step20762 : Forces 13 101 8 [4,1,7,6,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step20763 : Forces 13 101 8 [4,1,0,6,7,0,0,3,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step47568 : Forces 13 101 9 [4,1,0,6,0,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47569 : Forces 13 101 9 [4,1,8,6,0,7,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step47570 : Forces 13 101 9 [4,1,0,6,8,7,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step47571 : Forces 13 101 9 [4,1,0,6,0,7,8,3,0,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0x65964c4a0524e292622414834618828c2),(588,p 0x32caa525025271a314824418820c2),(589,p 0x325294)] ?_
  decide +kernel

theorem step47572 : Forces 13 101 9 [4,1,0,6,0,7,0,3,8,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step47573 : Forces 13 101 9 [4,1,0,6,0,7,0,3,0,8,0,2] [] Required := by
  refine priced 51 [(2,p 0x64c5a8c98941928e622414834618828c2),(1,p 0x64c5a8c98941524e622414834618828c2),(3,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step97514 : Forces 13 101 10 [4,1,0,6,0,7,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97515 : Forces 13 101 10 [4,1,9,6,0,7,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97516 : Forces 13 101 10 [4,1,0,6,9,7,0,3,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834618828c2),(1,p 0x1964c4a0990730839439c82c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step97517 : Forces 13 101 10 [4,1,0,6,0,7,9,3,0,0,8,2] [] Required := by
  refine priced 10000 [(312,p 0x1964c4a0524e252622414834618828c2),(313,p 0x1964c4a0524e25262241482c518828c2),(625,p 0xcaa525025271a314824418820c2),(625,p 0x5294)] ?_
  decide +kernel

theorem step97518 : Forces 13 101 10 [4,1,0,6,0,7,0,3,9,0,8,2] [] Required := by
  refine priced 102 [(3,p 0x19314918a41528e622414834618830c2),(2,p 0x19314918a41524e622394834618830c2),(6,p 0x19314914a41324e61e314824418820c2),(1,p 0x19314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step250370 : Forces 13 101 12 [4,1,0,6,0,7,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250371 : Forces 13 101 12 [4,1,11,6,0,7,0,3,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step250372 : Forces 13 101 12 [4,1,0,6,11,7,0,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step347310 : Forces 13 101 13 [4,1,0,6,0,7,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347311 : Forces 13 101 13 [4,1,12,6,0,7,11,3,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step347312 : Forces 13 101 13 [4,1,0,6,12,7,11,3,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step347313 : Forces 13 101 13 [4,1,0,6,0,7,11,3,12,9,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step250373 : Forces 13 101 12 [4,1,0,6,0,7,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step347310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347311⟩, True.intro⟩, step347312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250374 : Forces 13 101 12 [4,1,0,6,0,7,0,3,11,9,8,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163443 : Forces 13 101 11 [4,1,0,6,0,7,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step250370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250371⟩, True.intro⟩, step250372⟩, True.intro⟩, step250373⟩, True.intro⟩, step250374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97519 : Forces 13 101 10 [4,1,0,6,0,7,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step163443
  decide +kernel

theorem step47574 : Forces 13 101 9 [4,1,0,6,0,7,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step97514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97515⟩, True.intro⟩, step97516⟩, True.intro⟩, step97517⟩, True.intro⟩, step97518⟩, step97519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20764 : Forces 13 101 8 [4,1,0,6,0,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step47568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47569⟩, True.intro⟩, step47570⟩, True.intro⟩, step47571⟩, True.intro⟩, step47572⟩, step47573⟩, step47574⟩, True.intro⟩
  decide +kernel

theorem step20765 : Forces 13 101 8 [4,1,0,6,0,0,7,3,0,0,0,2] [] Required := by
  refine priced 9999 [(769,p 0xcb2c98940a49c9a241482c518828c2),(513,p 0x6595494a089a294824418820c2),(256,p 0x64a528318c)] ?_
  decide +kernel

theorem step20766 : Forces 13 101 8 [4,1,0,6,0,0,0,3,7,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb2629231482a9a239482c518828c2),(588,p 0xcb2629229482699e31482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step47575 : Forces 13 101 9 [4,1,0,6,0,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47576 : Forces 13 101 9 [4,1,8,6,0,0,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step47577 : Forces 13 101 9 [4,1,0,6,8,0,0,3,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47578 : Forces 13 101 9 [4,1,0,6,0,8,0,3,0,7,0,2] [] Required := by
  refine priced 51 [(2,p 0x64c5a8c98941928e622414834618828c2),(1,p 0x64c5a8c98941524e622414834618828c2),(3,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step47579 : Forces 13 101 9 [4,1,0,6,0,0,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c98940a49c9a241482c518828c2),(333,p 0x64c5a8a94940949c89a314824418820c2),(333,p 0x3262d45494a089a314824418820c2)] ?_
  decide +kernel

theorem step47580 : Forces 13 101 9 [4,1,0,6,0,0,0,3,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step97520 : Forces 13 101 10 [4,1,0,6,0,0,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step97521 : Forces 13 101 10 [4,1,9,6,0,0,0,3,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97522 : Forces 13 101 10 [4,1,0,6,9,0,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step250375 : Forces 13 101 12 [4,1,0,6,0,9,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250376 : Forces 13 101 12 [4,1,11,6,0,9,0,3,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step250377 : Forces 13 101 12 [4,1,0,6,11,9,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step347314 : Forces 13 101 13 [4,1,0,6,0,9,11,3,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347315 : Forces 13 101 13 [4,1,12,6,0,9,11,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347316 : Forces 13 101 13 [4,1,0,6,12,9,11,3,0,7,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step347317 : Forces 13 101 13 [4,1,0,6,0,9,11,3,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250378 : Forces 13 101 12 [4,1,0,6,0,9,11,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step347314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347315⟩, True.intro⟩, step347316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250379 : Forces 13 101 12 [4,1,0,6,0,9,0,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163444 : Forces 13 101 11 [4,1,0,6,0,9,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step250375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250376⟩, True.intro⟩, step250377⟩, True.intro⟩, step250378⟩, True.intro⟩, step250379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97523 : Forces 13 101 10 [4,1,0,6,0,9,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163444
  decide +kernel

theorem step97524 : Forces 13 101 10 [4,1,0,6,0,0,9,3,0,7,8,2] [] Required := by
  refine priced 9999 [(769,p 0xc98940a49c9a241482c518828c2),(513,p 0x5494a089a294824418820c2),(256,p 0x318c)] ?_
  decide +kernel

theorem step97525 : Forces 13 101 10 [4,1,0,6,0,0,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step47581 : Forces 13 101 9 [4,1,0,6,0,0,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step97520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97521⟩, True.intro⟩, step97522⟩, step97523⟩, step97524⟩, True.intro⟩, step97525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20767 : Forces 13 101 8 [4,1,0,6,0,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step47575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47576⟩, True.intro⟩, step47577⟩, step47578⟩, step47579⟩, True.intro⟩, step47580⟩, True.intro⟩, step47581⟩, True.intro⟩
  decide +kernel

theorem step47582 : Forces 13 101 9 [4,1,0,6,0,0,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47583 : Forces 13 101 9 [4,1,8,6,0,0,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47584 : Forces 13 101 9 [4,1,0,6,8,0,0,3,0,0,7,2] [] Required := by
  refine priced 73 [(5,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941544831431882c518828c2),(1,p 0x32c96941344731431882c518828c2),(4,p 0xa52839ce)] ?_
  decide +kernel

theorem step163445 : Forces 13 101 11 [4,1,0,6,0,8,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163446 : Forces 13 101 11 [4,1,10,6,0,8,0,3,0,0,7,2] [] Required := by
  refine priced 10001 [(411,p 0x1964c4a0a92731118a40c51852882942),(222,p 0x1964c4a0992731118a40c51852882942),(126,p 0x1964b4a0990731118a40a51852882942),(159,p 0x195ca4a0990731114a40a51852882942),(601,p 0xca64a50448398314a),(32,p 0x32992940839c294a),(31,p 0xa92948839c294a)] ?_
  decide +kernel

theorem step163447 : Forces 13 101 11 [4,1,0,6,10,8,0,3,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step250380 : Forces 13 101 12 [4,1,0,6,0,8,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250381 : Forces 13 101 12 [4,1,11,6,0,8,10,3,0,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step250382 : Forces 13 101 12 [4,1,0,6,11,8,10,3,0,0,7,2] [] Required := by
  refine priced 9999 [(533,p 0x659312814938a4984a4a34618830c2),(267,p 0x32c98940949c4a4c34618830c2),(133,p 0xcaa4a501c318818c2)] ?_
  decide +kernel

theorem step250383 : Forces 13 101 12 [4,1,0,6,0,8,10,3,11,0,7,2] [] Required := by
  refine priced 9999 [(385,p 0x64c524629029472241482c518828c2),(384,p 0x64c524629029472239482c518820c2),(577,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step250384 : Forces 13 101 12 [4,1,0,6,0,8,10,3,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step163448 : Forces 13 101 11 [4,1,0,6,0,8,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step250380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250381⟩, True.intro⟩, step250382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250383⟩, step250384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163449 : Forces 13 101 11 [4,1,0,6,0,8,0,3,10,0,7,2] [] Required := by
  refine priced 42 [(1,p 0x19314918a41524e62239482c518828c2),(2,p 0x19314918a41324e62239482c518828c2),(1,p 0x19314918a41324e62231482c518828c2),(1,p 0x19294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step250385 : Forces 13 101 12 [4,1,0,6,0,8,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250386 : Forces 13 101 12 [4,1,11,6,0,8,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step250387 : Forces 13 101 12 [4,1,0,6,11,8,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step250388 : Forces 13 101 12 [4,1,0,6,0,8,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step250389 : Forces 13 101 12 [4,1,0,6,0,8,0,3,11,10,7,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163450 : Forces 13 101 11 [4,1,0,6,0,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step250385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250386⟩, True.intro⟩, step250387⟩, True.intro⟩, step250388⟩, True.intro⟩, step250389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97526 : Forces 13 101 10 [4,1,0,6,0,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step163445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163446⟩, True.intro⟩, step163447⟩, True.intro⟩, step163448⟩, True.intro⟩, step163449⟩, step163450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47585 : Forces 13 101 9 [4,1,0,6,0,8,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97526
  decide +kernel

theorem step47586 : Forces 13 101 9 [4,1,0,6,0,0,8,3,0,0,7,2] [] Required := by
  refine priced 9999 [(769,p 0x32c98940a49c9a241482c518828c2),(171,p 0x32a94940949c89a294824418820c2),(342,p 0x194c94a089a294824418820c2),(256,p 0xa528318c),(171,p 0x5294)] ?_
  decide +kernel

theorem step47587 : Forces 13 101 9 [4,1,0,6,0,0,0,3,8,0,7,2] [] Required := by
  refine priced 10002 [(27,p 0x32629231482a9a2394834618830c2),(826,p 0x3262923148269a239482c518828c2),(320,p 0x32629229482699a314824418820c2),(54,p 0x294a22796294824418820c2),(213,p 0x1e318c)] ?_
  decide +kernel

theorem step163451 : Forces 13 101 11 [4,1,0,6,0,0,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step163452 : Forces 13 101 11 [4,1,10,6,0,0,0,3,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step163453 : Forces 13 101 11 [4,1,0,6,10,0,0,3,0,8,7,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step250390 : Forces 13 101 12 [4,1,0,6,0,10,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250391 : Forces 13 101 12 [4,1,11,6,0,10,0,3,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step250392 : Forces 13 101 12 [4,1,0,6,11,10,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step347318 : Forces 13 101 13 [4,1,0,6,0,10,11,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347319 : Forces 13 101 13 [4,1,12,6,0,10,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402986 : Forces 13 101 14 [4,1,0,6,12,10,11,3,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402987 : Forces 13 101 14 [4,1,13,6,12,10,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402988 : Forces 13 101 14 [4,1,0,6,12,10,11,3,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step347320 : Forces 13 101 13 [4,1,0,6,12,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step402986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347321 : Forces 13 101 13 [4,1,0,6,0,10,11,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250393 : Forces 13 101 12 [4,1,0,6,0,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step347318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347319⟩, True.intro⟩, step347320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250394 : Forces 13 101 12 [4,1,0,6,0,10,0,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163454 : Forces 13 101 11 [4,1,0,6,0,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step250390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250391⟩, True.intro⟩, step250392⟩, True.intro⟩, step250393⟩, True.intro⟩, step250394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250395 : Forces 13 101 12 [4,1,0,6,0,0,10,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250396 : Forces 13 101 12 [4,1,11,6,0,0,10,3,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step250397 : Forces 13 101 12 [4,1,0,6,11,0,10,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step347322 : Forces 13 101 13 [4,1,0,6,0,11,10,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347323 : Forces 13 101 13 [4,1,12,6,0,11,10,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step431653 : Forces 13 101 15 [4,1,0,6,12,11,10,3,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431654 : Forces 13 101 15 [4,1,14,6,12,11,10,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431655 : Forces 13 101 15 [4,1,0,6,12,11,10,3,14,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step402989 : Forces 13 101 14 [4,1,0,6,12,11,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step431653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347324 : Forces 13 101 13 [4,1,0,6,12,11,10,3,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step402989
  decide +kernel

theorem step347325 : Forces 13 101 13 [4,1,0,6,0,11,10,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250398 : Forces 13 101 12 [4,1,0,6,0,11,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step347322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347323⟩, True.intro⟩, step347324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250399 : Forces 13 101 12 [4,1,0,6,0,0,10,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163455 : Forces 13 101 11 [4,1,0,6,0,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step250395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250396⟩, True.intro⟩, step250397⟩, step250398⟩, True.intro⟩, True.intro⟩, step250399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163456 : Forces 13 101 11 [4,1,0,6,0,0,0,3,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step97527 : Forces 13 101 10 [4,1,0,6,0,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step163451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163452⟩, True.intro⟩, step163453⟩, step163454⟩, step163455⟩, True.intro⟩, step163456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47588 : Forces 13 101 9 [4,1,0,6,0,0,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97527
  decide +kernel

theorem step20768 : Forces 13 101 8 [4,1,0,6,0,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step47582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47583⟩, True.intro⟩, step47584⟩, step47585⟩, step47586⟩, True.intro⟩, step47587⟩, step47588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9259 : Forces 13 101 7 [4,1,0,6,0,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step20761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20762⟩, True.intro⟩, step20763⟩, step20764⟩, step20765⟩, True.intro⟩, step20766⟩, step20767⟩, step20768⟩, True.intro⟩
  decide +kernel

end Pure13L101
