import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11496 : Forces 13 101 8 [1,5,0,2,0,0,0,4,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step11497 : Forces 13 101 8 [1,5,7,2,0,0,0,4,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step11498 : Forces 13 101 8 [1,5,0,2,7,0,0,4,0,0,0,3] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

theorem step11499 : Forces 13 101 8 [1,5,0,2,0,7,0,4,0,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2c98941524e622414834518828c2),(1,p 0xcb2a94941320e61a314824418820c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step11500 : Forces 13 101 8 [1,5,0,2,0,0,7,4,0,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2c98940a49c9a2414834518828c2),(1,p 0xcb2a94940949c89a314824418820c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step11501 : Forces 13 101 8 [1,5,0,2,0,0,0,4,7,0,0,3] [] Required := by
  refine priced 10000 [(133,p 0xcb2629231482a9a2414834618830c2),(267,p 0xcb2629231482a9a241482c518828c2),(400,p 0xcb2629231482a99e39482c518828c2),(400,p 0xcb2529229482689a314824418820c2),(400,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25413 : Forces 13 101 9 [1,5,0,2,0,0,0,4,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25414 : Forces 13 101 9 [1,5,8,2,0,0,0,4,0,7,0,3] [] Required := by
  refine priced 10001 [(411,p 0x64c5a8c9894154d118a40c51852882942),(222,p 0x64c5a8c9894134d118a40c51852882942),(126,p 0x64c5a8c96941345118a40a51852882942),(159,p 0x64c5a8b94941345114a40a51852882942),(601,p 0x3262d44c94a08a2314a),(32,p 0x3262d44c94a089a294a),(31,p 0x18b5894a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step25415 : Forces 13 101 9 [1,5,0,2,8,0,0,4,0,7,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step25416 : Forces 13 101 9 [1,5,0,2,0,8,0,4,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941524e622414834518828c2),(1,p 0x64c5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step25417 : Forces 13 101 9 [1,5,0,2,0,0,8,4,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c9a2414834518828c2),(1,p 0x64c5a8a94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step25418 : Forces 13 101 9 [1,5,0,2,0,0,0,4,8,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step56217 : Forces 13 101 10 [1,5,0,2,0,0,0,4,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56218 : Forces 13 101 10 [1,5,9,2,0,0,0,4,0,7,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56219 : Forces 13 101 10 [1,5,0,2,9,0,0,4,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108130 : Forces 13 101 11 [1,5,0,2,0,9,0,4,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108131 : Forces 13 101 11 [1,5,10,2,0,9,0,4,0,7,8,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step108132 : Forces 13 101 11 [1,5,0,2,10,9,0,4,0,7,8,3] [] Required := by
  refine priced 9996 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(312,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step262706 : Forces 13 101 13 [1,5,0,2,0,9,10,4,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262707 : Forces 13 101 13 [1,5,12,2,0,9,10,4,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262708 : Forces 13 101 13 [1,5,0,2,12,9,10,4,0,7,8,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step262709 : Forces 13 101 13 [1,5,0,2,0,9,10,4,12,7,8,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174580 : Forces 13 101 12 [1,5,0,2,0,9,10,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step262706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262707⟩, True.intro⟩, step262708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108133 : Forces 13 101 11 [1,5,0,2,0,9,10,4,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step174580
  decide +kernel

theorem step108134 : Forces 13 101 11 [1,5,0,2,0,9,0,4,10,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step56220 : Forces 13 101 10 [1,5,0,2,0,9,0,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step108130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108131⟩, True.intro⟩, step108132⟩, True.intro⟩, step108133⟩, True.intro⟩, step108134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108135 : Forces 13 101 11 [1,5,0,2,0,0,9,4,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108136 : Forces 13 101 11 [1,5,10,2,0,0,9,4,0,7,8,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step108137 : Forces 13 101 11 [1,5,0,2,10,0,9,4,0,7,8,3] [] Required := by
  refine priced 10004 [(426,p 0x64c4a0624e4c8314418834518828c2),(425,p 0x64a4a04a4e44831441882c518828c2),(213,p 0x64a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step262710 : Forces 13 101 13 [1,5,0,2,0,10,9,4,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262711 : Forces 13 101 13 [1,5,12,2,0,10,9,4,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262712 : Forces 13 101 13 [1,5,0,2,12,10,9,4,0,7,8,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step262713 : Forces 13 101 13 [1,5,0,2,0,10,9,4,12,7,8,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174581 : Forces 13 101 12 [1,5,0,2,0,10,9,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step262710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262711⟩, True.intro⟩, step262712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108138 : Forces 13 101 11 [1,5,0,2,0,10,9,4,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step174581
  decide +kernel

theorem step108139 : Forces 13 101 11 [1,5,0,2,0,0,9,4,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step56221 : Forces 13 101 10 [1,5,0,2,0,0,9,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step108135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108136⟩, True.intro⟩, step108137⟩, step108138⟩, True.intro⟩, True.intro⟩, step108139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56222 : Forces 13 101 10 [1,5,0,2,0,0,0,4,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step25419 : Forces 13 101 9 [1,5,0,2,0,0,0,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step56217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56218⟩, True.intro⟩, step56219⟩, step56220⟩, step56221⟩, True.intro⟩, step56222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11502 : Forces 13 101 8 [1,5,0,2,0,0,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step25413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25414⟩, True.intro⟩, step25415⟩, step25416⟩, step25417⟩, True.intro⟩, step25418⟩, True.intro⟩, step25419⟩, True.intro⟩
  decide +kernel

theorem step25420 : Forces 13 101 9 [1,5,0,2,0,0,0,4,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25421 : Forces 13 101 9 [1,5,8,2,0,0,0,4,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25422 : Forces 13 101 9 [1,5,0,2,8,0,0,4,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step56223 : Forces 13 101 10 [1,5,0,2,0,8,0,4,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56224 : Forces 13 101 10 [1,5,9,2,0,8,0,4,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step56225 : Forces 13 101 10 [1,5,0,2,9,8,0,4,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step174582 : Forces 13 101 12 [1,5,0,2,0,8,9,4,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174583 : Forces 13 101 12 [1,5,11,2,0,8,9,4,0,0,7,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step174584 : Forces 13 101 12 [1,5,0,2,11,8,9,4,0,0,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step174585 : Forces 13 101 12 [1,5,0,2,0,8,9,4,11,0,7,3] [] Required := by
  refine priced 9996 [(317,p 0xc98a48c520628e294622414834518828c2),(397,p 0x64c5246290294722414834518828c2),(476,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step174586 : Forces 13 101 12 [1,5,0,2,0,8,9,4,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step108140 : Forces 13 101 11 [1,5,0,2,0,8,9,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step174582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174583⟩, True.intro⟩, step174584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174585⟩, step174586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56226 : Forces 13 101 10 [1,5,0,2,0,8,9,4,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108140
  decide +kernel

theorem step56227 : Forces 13 101 10 [1,5,0,2,0,8,0,4,9,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x19314918a41524e622414834518828c2),(1,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step174587 : Forces 13 101 12 [1,5,0,2,0,8,0,4,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174588 : Forces 13 101 12 [1,5,11,2,0,8,0,4,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step174589 : Forces 13 101 12 [1,5,0,2,11,8,0,4,0,9,7,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step174590 : Forces 13 101 12 [1,5,0,2,0,8,11,4,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174591 : Forces 13 101 12 [1,5,0,2,0,8,0,4,11,9,7,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108141 : Forces 13 101 11 [1,5,0,2,0,8,0,4,0,9,7,3] [] Required := by
  refine splitGap ?_ step174587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174588⟩, True.intro⟩, step174589⟩, True.intro⟩, step174590⟩, True.intro⟩, step174591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56228 : Forces 13 101 10 [1,5,0,2,0,8,0,4,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108141
  decide +kernel

theorem step25423 : Forces 13 101 9 [1,5,0,2,0,8,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step56223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56224⟩, True.intro⟩, step56225⟩, True.intro⟩, step56226⟩, True.intro⟩, step56227⟩, step56228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56229 : Forces 13 101 10 [1,5,0,2,0,0,8,4,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56230 : Forces 13 101 10 [1,5,9,2,0,0,8,4,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step56231 : Forces 13 101 10 [1,5,0,2,9,0,8,4,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step174592 : Forces 13 101 12 [1,5,0,2,0,9,8,4,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174593 : Forces 13 101 12 [1,5,11,2,0,9,8,4,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step174594 : Forces 13 101 12 [1,5,0,2,11,9,8,4,0,0,7,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step174595 : Forces 13 101 12 [1,5,0,2,0,9,8,4,11,0,7,3] [] Required := by
  refine priced 9996 [(317,p 0xc98a48c520628e294622414834518828c2),(397,p 0x64c5246290294722414834518828c2),(476,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step174596 : Forces 13 101 12 [1,5,0,2,0,9,8,4,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step108142 : Forces 13 101 11 [1,5,0,2,0,9,8,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step174592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174593⟩, True.intro⟩, step174594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174595⟩, step174596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56232 : Forces 13 101 10 [1,5,0,2,0,9,8,4,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108142
  decide +kernel

theorem step56233 : Forces 13 101 10 [1,5,0,2,0,0,8,4,9,0,7,3] [] Required := by
  refine priced 9999 [(85,p 0x19314918a40c51caa241482c518828c2),(684,p 0x19314918a40a51c9a241482c518828c2),(513,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step174597 : Forces 13 101 12 [1,5,0,2,0,0,8,4,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174598 : Forces 13 101 12 [1,5,11,2,0,0,8,4,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step174599 : Forces 13 101 12 [1,5,0,2,11,0,8,4,0,9,7,3] [] Required := by
  refine priced 10003 [(773,p 0x64c4a0524e4c8314418834518828c2),(85,p 0x64c4a0524e44631431882c518828c2),(215,p 0x2a4a5044631431882c418820c2)] ?_
  decide +kernel

theorem step174600 : Forces 13 101 12 [1,5,0,2,0,11,8,4,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174601 : Forces 13 101 12 [1,5,0,2,0,0,8,4,11,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step108143 : Forces 13 101 11 [1,5,0,2,0,0,8,4,0,9,7,3] [] Required := by
  refine splitGap ?_ step174597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174598⟩, True.intro⟩, step174599⟩, step174600⟩, True.intro⟩, True.intro⟩, step174601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56234 : Forces 13 101 10 [1,5,0,2,0,0,8,4,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108143
  decide +kernel

theorem step25424 : Forces 13 101 9 [1,5,0,2,0,0,8,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step56229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56230⟩, True.intro⟩, step56231⟩, step56232⟩, True.intro⟩, True.intro⟩, step56233⟩, step56234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25425 : Forces 13 101 9 [1,5,0,2,0,0,0,4,8,0,7,3] [] Required := by
  refine priced 10001 [(385,p 0x32629231482a9a2414834518828c2),(384,p 0x32629231482a99e394834518828c2),(385,p 0x325a9229482699a314824418820c2)] ?_
  decide +kernel

theorem step56235 : Forces 13 101 10 [1,5,0,2,0,0,0,4,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56236 : Forces 13 101 10 [1,5,9,2,0,0,0,4,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step56237 : Forces 13 101 10 [1,5,0,2,9,0,0,4,0,8,7,3] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544731439882c518828c2),(1333,p 0x1e318c)] ?_
  decide +kernel

theorem step174602 : Forces 13 101 12 [1,5,0,2,0,9,0,4,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174603 : Forces 13 101 12 [1,5,11,2,0,9,0,4,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step174604 : Forces 13 101 12 [1,5,0,2,11,9,0,4,0,8,7,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step174605 : Forces 13 101 12 [1,5,0,2,0,9,11,4,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step174606 : Forces 13 101 12 [1,5,0,2,0,9,0,4,11,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step108144 : Forces 13 101 11 [1,5,0,2,0,9,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step174602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174603⟩, True.intro⟩, step174604⟩, True.intro⟩, step174605⟩, True.intro⟩, step174606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56238 : Forces 13 101 10 [1,5,0,2,0,9,0,4,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108144
  decide +kernel

theorem step174607 : Forces 13 101 12 [1,5,0,2,0,0,9,4,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174608 : Forces 13 101 12 [1,5,11,2,0,0,9,4,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step174609 : Forces 13 101 12 [1,5,0,2,11,0,9,4,0,8,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step262714 : Forces 13 101 13 [1,5,0,2,0,11,9,4,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262715 : Forces 13 101 13 [1,5,12,2,0,11,9,4,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262716 : Forces 13 101 13 [1,5,0,2,12,11,9,4,0,8,7,3] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step262717 : Forces 13 101 13 [1,5,0,2,0,11,9,4,12,8,7,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174610 : Forces 13 101 12 [1,5,0,2,0,11,9,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step262714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262715⟩, True.intro⟩, step262716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174611 : Forces 13 101 12 [1,5,0,2,0,0,9,4,11,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step108145 : Forces 13 101 11 [1,5,0,2,0,0,9,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step174607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174608⟩, True.intro⟩, step174609⟩, step174610⟩, True.intro⟩, True.intro⟩, step174611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56239 : Forces 13 101 10 [1,5,0,2,0,0,9,4,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108145
  decide +kernel

theorem step56240 : Forces 13 101 10 [1,5,0,2,0,0,0,4,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step25426 : Forces 13 101 9 [1,5,0,2,0,0,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step56235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56236⟩, True.intro⟩, step56237⟩, step56238⟩, step56239⟩, True.intro⟩, step56240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11503 : Forces 13 101 8 [1,5,0,2,0,0,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step25420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25421⟩, True.intro⟩, step25422⟩, step25423⟩, step25424⟩, True.intro⟩, step25425⟩, step25426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4716 : Forces 13 101 7 [1,5,0,2,0,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step11496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11497⟩, True.intro⟩, step11498⟩, step11499⟩, step11500⟩, True.intro⟩, step11501⟩, step11502⟩, step11503⟩, True.intro⟩
  decide +kernel

theorem step1695 : Forces 13 101 6 [1,5,0,2,0,0,0,4,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step4716
  decide +kernel

theorem step1696 : Forces 13 101 6 [1,0,5,2,0,0,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(408,p 0x1965931282e9a2414818a3162882),(204,p 0x1965931282a9a2414818a3162882),(204,p 0x196592d282689a314814a3122082),(408,p 0xcb2a92941144d18a4122082),(205,p 0xc94a50f18c60a1082),(1020,p 0xb5ac1084)] ?_
  decide +kernel

theorem step1697 : Forces 13 101 6 [1,0,0,2,5,0,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(408,p 0x1965931282e99062883106962882),(204,p 0x1965931282a99062883106962882),(204,p 0x196592d282688c62863105922082),(408,p 0x1965525282288c62863104922082),(205,p 0xc94a50f18c60a1082),(1020,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4717 : Forces 13 101 7 [1,0,0,2,0,5,0,4,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step4718 : Forces 13 101 7 [1,6,0,2,0,5,0,4,0,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2c98941528e622414834518828c2),(1,p 0xcb2a94941120e61a314824418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step4719 : Forces 13 101 7 [1,0,6,2,0,5,0,4,0,0,0,3] [] Required := by
  refine priced 10002 [(361,p 0xcb2c98941528e622414818a31a3082),(302,p 0xcb2c98941528e622394818a3122082),(60,p 0x65964c4a0992730f18a4122082),(482,p 0x6595494a0890730d18a4122082),(241,p 0x19294a0a1082),(843,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4720 : Forces 13 101 7 [1,0,0,2,6,5,0,4,0,0,0,3] [] Required := by
  refine priced 10002 [(361,p 0xcb2c98941528e610728839069a3082),(302,p 0xcb2c98941528e61072873906922082),(60,p 0x65964c4a099273073944922082),(482,p 0x32caa4a504483984922082),(241,p 0x19294a0a1082),(843,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4721 : Forces 13 101 7 [1,0,0,2,0,5,6,4,0,0,0,3] [] Required := by
  refine priced 10002 [(361,p 0xcb2c98940a49c524c44829069a3082),(302,p 0xcb2c98940a49c524c4472906922082),(60,p 0xcb2c98940949c4a4c3c62904922082),(482,p 0x32caa4a503462904922082),(241,p 0x19294a0a1082),(843,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4722 : Forces 13 101 7 [1,0,0,2,0,5,0,4,6,0,0,3] [] Required := by
  refine priced 10003 [(769,p 0xcb2629231482a49cc4472906962882),(193,p 0xcb2629231482649cc3462904922082),(192,p 0x65729492649cc3462904922082),(769,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4723 : Forces 13 101 7 [1,0,0,2,0,5,0,4,0,6,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a51cc4482906962882),(1,p 0xc98b51529282241cc3462904922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11504 : Forces 13 101 8 [1,0,0,2,0,5,0,4,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step108146 : Forces 13 101 11 [1,7,0,2,0,5,0,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108147 : Forces 13 101 11 [1,7,10,2,0,5,0,4,0,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step108148 : Forces 13 101 11 [1,7,0,2,10,5,0,4,0,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(834,p 0x5c94a439ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step174612 : Forces 13 101 12 [1,7,0,2,0,5,10,4,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174613 : Forces 13 101 12 [1,7,11,2,0,5,10,4,0,0,6,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step174614 : Forces 13 101 12 [1,7,0,2,11,5,10,4,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step174615 : Forces 13 101 12 [1,7,0,2,0,5,10,4,11,0,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step262718 : Forces 13 101 13 [1,7,0,2,0,5,10,4,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262719 : Forces 13 101 13 [1,7,12,2,0,5,10,4,0,11,6,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step262720 : Forces 13 101 13 [1,7,0,2,12,5,10,4,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step262721 : Forces 13 101 13 [1,7,0,2,0,5,10,4,12,11,6,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174616 : Forces 13 101 12 [1,7,0,2,0,5,10,4,0,11,6,3] [] Required := by
  refine splitGap ?_ step262718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262719⟩, True.intro⟩, step262720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108149 : Forces 13 101 11 [1,7,0,2,0,5,10,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step174612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174613⟩, True.intro⟩, step174614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174615⟩, step174616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108150 : Forces 13 101 11 [1,7,0,2,0,5,0,4,10,0,6,3] [] Required := by
  refine priced 33 [(2,p 0x19314918a41524e622414834518828c2),(1,p 0x19314916a41324e61a31482c418820c2),(1,p 0xc96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step174617 : Forces 13 101 12 [1,7,0,2,0,5,0,4,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174618 : Forces 13 101 12 [1,7,11,2,0,5,0,4,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step174619 : Forces 13 101 12 [1,7,0,2,11,5,0,4,0,10,6,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step174620 : Forces 13 101 12 [1,7,0,2,0,5,11,4,0,10,6,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step174621 : Forces 13 101 12 [1,7,0,2,0,5,0,4,11,10,6,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108151 : Forces 13 101 11 [1,7,0,2,0,5,0,4,0,10,6,3] [] Required := by
  refine splitGap ?_ step174617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174618⟩, True.intro⟩, step174619⟩, True.intro⟩, step174620⟩, True.intro⟩, step174621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56241 : Forces 13 101 10 [1,7,0,2,0,5,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step108146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108147⟩, True.intro⟩, step108148⟩, True.intro⟩, step108149⟩, True.intro⟩, step108150⟩, step108151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25427 : Forces 13 101 9 [1,7,0,2,0,5,0,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56241
  decide +kernel

theorem step11505 : Forces 13 101 8 [1,7,0,2,0,5,0,4,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step25427
  decide +kernel

theorem step11506 : Forces 13 101 8 [1,0,7,2,0,5,0,4,0,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11507 : Forces 13 101 8 [1,0,0,2,7,5,0,4,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11508 : Forces 13 101 8 [1,0,0,2,0,5,7,4,0,0,6,3] [] Required := by
  refine priced 9998 [(294,p 0x32c98940c49c624c4c929089e3882),(147,p 0x32c98940a49c4a4c4482906922082),(441,p 0x32b94940949c4a4c3c72904922082),(1471,p 0xa52838a1082)] ?_
  decide +kernel

theorem step11509 : Forces 13 101 8 [1,0,0,2,0,5,0,4,7,0,6,3] [] Required := by
  refine priced 10004 [(117,p 0x32629231483261cc4c929089e3882),(13,p 0x32629231483261cc4482906962882),(325,p 0x32629231482a49cc4482906962882),(13,p 0x32629231482a49cc4482906922082),(571,p 0x3262922d482649cc3462906922082),(13,p 0x3262922d482649cc3462904922082)] ?_
  decide +kernel

theorem step11510 : Forces 13 101 8 [1,0,0,2,0,5,0,4,0,7,6,3] [] Required := by
  refine priced 10000 [(312,p 0x1931282e51cc4482906962882),(313,p 0x1931282a49cc4482906962882),(312,p 0x1729282241cc3462904922082),(313,p 0x1525282241cc3462904922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step4724 : Forces 13 101 7 [1,0,0,2,0,5,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step11504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11505⟩, step11506⟩, True.intro⟩, step11507⟩, True.intro⟩, step11508⟩, True.intro⟩, step11509⟩, step11510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1698 : Forces 13 101 6 [1,0,0,2,0,5,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step4717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4718⟩, step4719⟩, True.intro⟩, step4720⟩, True.intro⟩, step4721⟩, True.intro⟩, step4722⟩, step4723⟩, step4724⟩, True.intro⟩
  decide +kernel

theorem step1699 : Forces 13 101 6 [1,0,0,2,0,0,5,4,0,0,0,3] [] Required := by
  refine priced 10000 [(769,p 0x1965931281693934482906962882),(385,p 0xcb299294112c52904922082),(384,p 0x32529418c60a1082),(385,p 0x316b0a1082)] ?_
  decide +kernel

theorem step1700 : Forces 13 101 6 [1,0,0,2,0,0,0,4,5,0,0,3] [] Required := by
  refine priced 10000 [(303,p 0x1964c52462905533c72906962882),(152,p 0x1964c52462904d33c72905962882),(151,p 0x1964c5245a904d33c72905962882),(152,p 0x1964c5245a904d33c72905922082),(454,p 0x1964c52452904d33c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4725 : Forces 13 101 7 [1,0,0,2,0,0,0,4,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step4726 : Forces 13 101 7 [1,6,0,2,0,0,0,4,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282e9a2414834518828c2),(1,p 0xc98b51529282289a314824418820c2),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step4727 : Forces 13 101 7 [1,0,6,2,0,0,0,4,0,5,0,3] [] Required := by
  refine priced 10004 [(198,p 0xc98b519312832ba2414820a31a3082),(39,p 0xc98b51931282e99e39481ca3162882),(237,p 0xc98b5192d282a89e314818a3162882),(40,p 0xc98b5192d282689e314818a3122082),(277,p 0xc98b51925282689e314814a3122082),(39,p 0xc98b51925282689a314814a3122082),(296,p 0xc98b51525282289a294814a3122082),(317,p 0x64c5a8a92941144d14a4122082)] ?_
  decide +kernel

theorem step4728 : Forces 13 101 7 [1,0,0,2,6,0,0,4,0,5,0,3] [] Required := by
  refine priced 10003 [(526,p 0xc98b51931282a99062883106962882),(527,p 0xc98b5192d282689062873105962882)] ?_
  decide +kernel

theorem step4729 : Forces 13 101 7 [1,0,0,2,0,6,0,4,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a51cc4482906962882),(1,p 0xc98b51529282241cc3462904922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4730 : Forces 13 101 7 [1,0,0,2,0,0,6,4,0,5,0,3] [] Required := by
  refine priced 10004 [(631,p 0xc98b51931281893954482907962882),(90,p 0xc98b5192d281493914482906962882),(180,p 0x19316a1294912c52904922082),(180,p 0x19316a12948f2c52904922082),(811,p 0x316b0a1082)] ?_
  decide +kernel

theorem step4731 : Forces 13 101 7 [1,0,0,2,0,0,0,4,6,5,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step11511 : Forces 13 101 8 [1,0,0,2,0,0,0,4,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step108152 : Forces 13 101 11 [1,7,0,2,0,0,0,4,0,5,6,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step108153 : Forces 13 101 11 [1,7,10,2,0,0,0,4,0,5,6,3] [] Required := by
  refine priced 9999 [(714,p 0x32625044f3462902946),(1429,p 0x1325282279a2948),(714,p 0x1325282269a2948)] ?_
  decide +kernel

theorem step108154 : Forces 13 101 11 [1,7,0,2,10,0,0,4,0,5,6,3] [] Required := by
  refine priced 9 [(1,p 0xc98941344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step262722 : Forces 13 101 13 [1,7,0,2,0,10,0,4,0,5,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262723 : Forces 13 101 13 [1,7,12,2,0,10,0,4,0,5,6,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262724 : Forces 13 101 13 [1,7,0,2,12,10,0,4,0,5,6,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353220 : Forces 13 101 14 [1,7,0,2,0,10,12,4,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353221 : Forces 13 101 14 [1,7,13,2,0,10,12,4,0,5,6,3] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step353222 : Forces 13 101 14 [1,7,0,2,13,10,12,4,0,5,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e34518828c2)] ?_
  decide +kernel

theorem step353223 : Forces 13 101 14 [1,7,0,2,0,10,12,4,13,5,6,3] [] Required := by
  refine collision 5 7 7 10 22 ?_
  decide +kernel

theorem step262725 : Forces 13 101 13 [1,7,0,2,0,10,12,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step353220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353221⟩, True.intro⟩, step353222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262726 : Forces 13 101 13 [1,7,0,2,0,10,0,4,12,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174622 : Forces 13 101 12 [1,7,0,2,0,10,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step262722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262723⟩, True.intro⟩, step262724⟩, True.intro⟩, step262725⟩, True.intro⟩, step262726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108155 : Forces 13 101 11 [1,7,0,2,0,10,0,4,0,5,6,3] [] Required := by
  refine advance 9 11 ?_ step174622
  decide +kernel

theorem step108156 : Forces 13 101 11 [1,7,0,2,0,0,10,4,0,5,6,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step108157 : Forces 13 101 11 [1,7,0,2,0,0,0,4,10,5,6,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step56242 : Forces 13 101 10 [1,7,0,2,0,0,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step108152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108153⟩, True.intro⟩, step108154⟩, step108155⟩, step108156⟩, True.intro⟩, step108157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25428 : Forces 13 101 9 [1,7,0,2,0,0,0,4,0,5,6,3] [] Required := by
  refine advance 10 12 ?_ step56242
  decide +kernel

theorem step11512 : Forces 13 101 8 [1,7,0,2,0,0,0,4,0,5,6,3] [] Required := by
  refine advance 0 2 ?_ step25428
  decide +kernel

theorem step11513 : Forces 13 101 8 [1,0,7,2,0,0,0,4,0,5,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step11514 : Forces 13 101 8 [1,0,0,2,7,0,0,4,0,5,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11515 : Forces 13 101 8 [1,0,0,2,0,7,0,4,0,5,6,3] [] Required := by
  refine priced 16 [(1,p 0x1931282a49cc4482906962882),(1,p 0x1729282241cc3462904922082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step11516 : Forces 13 101 8 [1,0,0,2,0,0,7,4,0,5,6,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11517 : Forces 13 101 8 [1,0,0,2,0,0,0,4,7,5,6,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step4732 : Forces 13 101 7 [1,0,0,2,0,0,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step11511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11512⟩, step11513⟩, True.intro⟩, step11514⟩, step11515⟩, step11516⟩, True.intro⟩, step11517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1701 : Forces 13 101 6 [1,0,0,2,0,0,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step4725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4726⟩, step4727⟩, True.intro⟩, step4728⟩, step4729⟩, step4730⟩, True.intro⟩, step4731⟩, True.intro⟩, step4732⟩, True.intro⟩
  decide +kernel

end Pure13L101
