import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1611 : Forces 13 101 6 [1,3,0,2,0,0,0,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca69a239482c518828c2),(1,p 0xcb2cb29a689e314824418820c2),(1,p 0xcb2ca69a279a29481c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1612 : Forces 13 101 6 [1,3,5,2,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0x6596596534d11ca40a51852882942),(1,p 0xcb2cb29a689e3148),(1,p 0xcb2ca69a279a2948),(6,p 0x6318)] ?_
  decide +kernel

theorem step1613 : Forces 13 101 6 [1,3,0,2,5,0,0,0,0,0,0,0] [] Required := by
  refine priced 10000 [(294,p 0x6596596554c9314398834518828c2),(294,p 0x6596595d344831439882c518828c2),(294,p 0x6596595d344831431882c518828c2),(589,p 0x32cb2aa689e398a1c318818c2),(1176,p 0x325ad6),(2647,p 0x6318)] ?_
  decide +kernel

theorem step1614 : Forces 13 101 6 [1,3,0,2,0,5,0,0,0,0,0,0] [] Required := by
  refine priced 10004 [(455,p 0x65965965524e62241482c518828c2),(227,p 0x65965955320e61e39482c518820c2),(227,p 0x65965955320e61e394824418820c2),(455,p 0x6596574d120e61a314824418820c2),(1363,p 0x325ad6),(1364,p 0x6318)] ?_
  decide +kernel

theorem step1615 : Forces 13 101 6 [1,3,0,2,0,0,5,0,0,0,0,0] [] Required := by
  refine priced 9998 [(58,p 0x65965964b41c9a2414834518828c2),(58,p 0x65965964b41c9a241482c518828c2),(58,p 0x6596595ca41c9a241482c518828c2),(349,p 0x6596595ca41c8a239482c518828c2),(175,p 0x65965954941c89e394824418820c2),(349,p 0x65965754941c89e314824418820c2),(174,p 0x6596574c941c89e314824418820c2),(174,p 0x6596574c841c89e314824418820c2)] ?_
  decide +kernel

theorem step1616 : Forces 13 101 6 [1,3,0,2,0,0,0,5,0,0,0,0] [] Required := by
  refine priced 9998 [(357,p 0x65965931282eaa2414834618830c2),(357,p 0x65965931282a9a2394834518828c2),(179,p 0x65965729282289a314824418820c2),(178,p 0x659655252822896294824418820c2),(358,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step1617 : Forces 13 101 6 [1,3,0,2,0,0,0,0,5,0,0,0] [] Required := by
  refine priced 10000 [(667,p 0x65964c524ca69a239482c518828c2),(666,p 0x65964c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step1618 : Forces 13 101 6 [1,3,0,2,0,0,0,0,0,5,0,0] [] Required := by
  refine priced 10002 [(278,p 0x659316a32caa8a239482c518828c2),(278,p 0x659316a32baa8a239482c518828c2),(555,p 0x659316a32aa289e394824418820c2),(278,p 0x659316a2eaa289a314824418820c2),(278,p 0x1964b5a889e318c),(277,p 0x192d6b2239ce)] ?_
  decide +kernel

theorem step1619 : Forces 13 101 6 [1,3,0,2,0,0,0,0,0,0,5,0] [] Required := by
  refine priced 10001 [(435,p 0x64c62ccb2cae9a2414834518828c2),(217,p 0x64c62ccb2ba689e39482c418820c2),(218,p 0x64c62ccb29a689e39482c418820c2),(434,p 0x64c62ccae9a289a314824418820c2),(4783,p 0x6318)] ?_
  decide +kernel

theorem step4597 : Forces 13 101 7 [1,3,0,2,0,0,0,0,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step4598 : Forces 13 101 7 [1,3,6,2,0,0,0,0,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step4599 : Forces 13 101 7 [1,3,0,2,6,0,0,0,0,0,0,5] [] Required := by
  refine priced 10005 [(152,p 0x196596554c8314418834618830c2),(151,p 0x1965965544831441882c518828c2),(152,p 0x1965965544831439882c518828c2),(151,p 0x196595d344831439882c518828c2),(455,p 0x1965955344731439882c518828c2),(909,p 0x32aa689e318c),(151,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step4600 : Forces 13 101 7 [1,3,0,2,0,6,0,0,0,0,0,5] [] Required := by
  refine priced 9999 [(345,p 0x1965965524e622414834618828c2),(689,p 0x1965955320e61e394824418820c2),(115,p 0x1965955120e61a314824418820c2),(230,p 0x196554d120e61a314824418820c2),(230,p 0xc5ac4210)] ?_
  decide +kernel

theorem step4601 : Forces 13 101 7 [1,3,0,2,0,0,6,0,0,0,0,5] [] Required := by
  refine priced 10001 [(519,p 0x196595ca41c9a239482c518828c2),(520,p 0x1965954941c89e39482c418820c2),(130,p 0x1965754941c89a31482c418820c2),(130,p 0x196554c841c89a314824418820c2),(389,p 0xb94a508420318c)] ?_
  decide +kernel

theorem step4602 : Forces 13 101 7 [1,3,0,2,0,0,0,6,0,0,0,5] [] Required := by
  refine priced 10003 [(455,p 0x1965931282a9a241482c518828c2),(227,p 0x1965929282689e39482c518820c2),(227,p 0x1965929282689e394824418820c2),(455,p 0x1965725282289a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step4603 : Forces 13 101 7 [1,3,0,2,0,0,0,0,6,0,0,5] [] Required := by
  refine priced 50 [(1,p 0x1964c524caa99e394834518828c2),(1,p 0x1964c524ba699e394834518828c2),(1,p 0x1964c524ba699e39482c518828c2),(3,p 0x1964c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step4604 : Forces 13 101 7 [1,3,0,2,0,0,0,0,0,6,0,5] [] Required := by
  refine priced 10000 [(256,p 0x19316a32caa9a2414834518828c2),(257,p 0x19316a32baa89e39482c518828c2),(513,p 0x19316a32aa689e39482c418820c2),(256,p 0x19316a2eaa289a314824418820c2),(513,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step11363 : Forces 13 101 8 [1,3,0,2,0,0,0,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step11364 : Forces 13 101 8 [1,3,7,2,0,0,0,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step11365 : Forces 13 101 8 [1,3,0,2,7,0,0,0,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

theorem step25113 : Forces 13 101 9 [1,3,0,2,0,7,0,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step25114 : Forces 13 101 9 [1,3,8,2,0,7,0,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step25115 : Forces 13 101 9 [1,3,0,2,8,7,0,0,0,0,6,5] [] Required := by
  refine priced 10002 [(667,p 0x32cb2a92730839441c834618830c2),(333,p 0x32caa890730739439c824418820c2),(333,p 0xba689e39cc),(334,p 0x2a4a52)] ?_
  decide +kernel

theorem step25116 : Forces 13 101 9 [1,3,0,2,0,7,8,0,0,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x32baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55632 : Forces 13 101 10 [1,3,0,2,0,7,0,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55633 : Forces 13 101 10 [1,3,9,2,0,7,0,8,0,0,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55634 : Forces 13 101 10 [1,3,0,2,9,7,0,8,0,0,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55635 : Forces 13 101 10 [1,3,0,2,0,7,9,8,0,0,6,5] [] Required := by
  refine priced 10004 [(455,p 0x1964c4a05a4e292622414834618830c2),(606,p 0xcae525025271e314824418820c2),(151,p 0x65525281a314824418820c2)] ?_
  decide +kernel

theorem step55636 : Forces 13 101 10 [1,3,0,2,0,7,0,8,9,0,6,5] [] Required := by
  refine priced 10002 [(83,p 0x19314918a41728e626414834618830c2),(417,p 0x19314918a41524e622394834618830c2),(167,p 0x19314916a41324e61e314824418820c2),(500,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step107408 : Forces 13 101 11 [1,3,0,2,0,7,0,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107409 : Forces 13 101 11 [1,3,10,2,0,7,0,8,0,9,6,5] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step107410 : Forces 13 101 11 [1,3,0,2,10,7,0,8,0,9,6,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0992730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step261956 : Forces 13 101 13 [1,3,0,2,0,7,10,8,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261957 : Forces 13 101 13 [1,3,12,2,0,7,10,8,0,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step261958 : Forces 13 101 13 [1,3,0,2,12,7,10,8,0,9,6,5] [] Required := by
  refine priced 10000 [(263,p 0x19312814938a4984a4a34618830c2),(395,p 0xc98940949c4a4c34618830c2),(263,p 0xc98940949c4a4c34418820c2)] ?_
  decide +kernel

theorem step261959 : Forces 13 101 13 [1,3,0,2,0,7,10,8,12,9,6,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step173688 : Forces 13 101 12 [1,3,0,2,0,7,10,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step261956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261957⟩, True.intro⟩, step261958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107411 : Forces 13 101 11 [1,3,0,2,0,7,10,8,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step173688
  decide +kernel

theorem step107412 : Forces 13 101 11 [1,3,0,2,0,7,0,8,10,9,6,5] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step55637 : Forces 13 101 10 [1,3,0,2,0,7,0,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step107408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107409⟩, True.intro⟩, step107410⟩, True.intro⟩, step107411⟩, True.intro⟩, step107412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25117 : Forces 13 101 9 [1,3,0,2,0,7,0,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step55632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55633⟩, True.intro⟩, step55634⟩, True.intro⟩, step55635⟩, True.intro⟩, step55636⟩, step55637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25118 : Forces 13 101 9 [1,3,0,2,0,7,0,0,8,0,6,5] [] Required := by
  refine priced 10000 [(833,p 0x3262925d324e61e39482c518828c2),(417,p 0x3262925d324e61e394824418820c2)] ?_
  decide +kernel

theorem step55638 : Forces 13 101 10 [1,3,0,2,0,7,0,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55639 : Forces 13 101 10 [1,3,9,2,0,7,0,0,0,8,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55640 : Forces 13 101 10 [1,3,0,2,9,7,0,0,0,8,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55641 : Forces 13 101 10 [1,3,0,2,0,7,9,0,0,8,6,5] [] Required := by
  refine priced 7 [(1,p 0xcaa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step107413 : Forces 13 101 11 [1,3,0,2,0,7,0,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107414 : Forces 13 101 11 [1,3,10,2,0,7,0,9,0,8,6,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step107415 : Forces 13 101 11 [1,3,0,2,10,7,0,9,0,8,6,5] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step107416 : Forces 13 101 11 [1,3,0,2,0,7,10,9,0,8,6,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step107417 : Forces 13 101 11 [1,3,0,2,0,7,0,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step55642 : Forces 13 101 10 [1,3,0,2,0,7,0,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step107413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107414⟩, True.intro⟩, step107415⟩, True.intro⟩, step107416⟩, True.intro⟩, step107417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55643 : Forces 13 101 10 [1,3,0,2,0,7,0,0,9,8,6,5] [] Required := by
  refine priced 7 [(1,p 0x55320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25119 : Forces 13 101 9 [1,3,0,2,0,7,0,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step55638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55639⟩, True.intro⟩, step55640⟩, True.intro⟩, step55641⟩, step55642⟩, step55643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11366 : Forces 13 101 8 [1,3,0,2,0,7,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step25113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25114⟩, True.intro⟩, step25115⟩, True.intro⟩, step25116⟩, step25117⟩, step25118⟩, step25119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25120 : Forces 13 101 9 [1,3,0,2,0,0,7,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25121 : Forces 13 101 9 [1,3,8,2,0,0,7,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step25122 : Forces 13 101 9 [1,3,0,2,8,0,7,0,0,0,6,5] [] Required := by
  refine priced 10000 [(926,p 0x32cae520e44831441882c518828c2),(185,p 0x32ca6420e44731439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step25123 : Forces 13 101 9 [1,3,0,2,0,8,7,0,0,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x32baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step55644 : Forces 13 101 10 [1,3,0,2,0,0,7,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step55645 : Forces 13 101 10 [1,3,9,2,0,0,7,8,0,0,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55646 : Forces 13 101 10 [1,3,0,2,9,0,7,8,0,0,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107418 : Forces 13 101 11 [1,3,0,2,0,9,7,8,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step107419 : Forces 13 101 11 [1,3,10,2,0,9,7,8,0,0,6,5] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step107420 : Forces 13 101 11 [1,3,0,2,10,9,7,8,0,0,6,5] [] Required := by
  refine priced 9998 [(833,p 0x32c98940949c4a4c34618830c2),(834,p 0x2e4a52),(833,p 0x2a4a52)] ?_
  decide +kernel

theorem step107421 : Forces 13 101 11 [1,3,0,2,0,9,7,8,10,0,6,5] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step107422 : Forces 13 101 11 [1,3,0,2,0,9,7,8,0,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step55647 : Forces 13 101 10 [1,3,0,2,0,9,7,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step107418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107419⟩, True.intro⟩, step107420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107421⟩, step107422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55648 : Forces 13 101 10 [1,3,0,2,0,0,7,8,9,0,6,5] [] Required := by
  refine priced 10002 [(79,p 0x19314918a40b51c9a239482c518828c2),(715,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc98a48a52099e314824418820c2),(159,p 0x5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step55649 : Forces 13 101 10 [1,3,0,2,0,0,7,8,0,9,6,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step25124 : Forces 13 101 9 [1,3,0,2,0,0,7,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step55644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55645⟩, True.intro⟩, step55646⟩, step55647⟩, True.intro⟩, True.intro⟩, step55648⟩, step55649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25125 : Forces 13 101 9 [1,3,0,2,0,0,7,0,8,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step55650 : Forces 13 101 10 [1,3,0,2,0,0,7,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55651 : Forces 13 101 10 [1,3,9,2,0,0,7,0,0,8,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55652 : Forces 13 101 10 [1,3,0,2,9,0,7,0,0,8,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55653 : Forces 13 101 10 [1,3,0,2,0,9,7,0,0,8,6,5] [] Required := by
  refine priced 7 [(1,p 0xcaa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step107423 : Forces 13 101 11 [1,3,0,2,0,0,7,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107424 : Forces 13 101 11 [1,3,10,2,0,0,7,9,0,8,6,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step107425 : Forces 13 101 11 [1,3,0,2,10,0,7,9,0,8,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step261960 : Forces 13 101 13 [1,3,0,2,0,10,7,9,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261961 : Forces 13 101 13 [1,3,12,2,0,10,7,9,0,8,6,5] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step261962 : Forces 13 101 13 [1,3,0,2,12,10,7,9,0,8,6,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step261963 : Forces 13 101 13 [1,3,0,2,0,10,7,9,12,8,6,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step173689 : Forces 13 101 12 [1,3,0,2,0,10,7,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step261960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261961⟩, True.intro⟩, step261962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107426 : Forces 13 101 11 [1,3,0,2,0,10,7,9,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step173689
  decide +kernel

theorem step107427 : Forces 13 101 11 [1,3,0,2,0,0,7,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step55654 : Forces 13 101 10 [1,3,0,2,0,0,7,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step107423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107424⟩, True.intro⟩, step107425⟩, step107426⟩, True.intro⟩, True.intro⟩, step107427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55655 : Forces 13 101 10 [1,3,0,2,0,0,7,0,9,8,6,5] [] Required := by
  refine priced 7 [(1,p 0x54941c89e39482c418820c2)] ?_
  decide +kernel

theorem step25126 : Forces 13 101 9 [1,3,0,2,0,0,7,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step55650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55651⟩, True.intro⟩, step55652⟩, step55653⟩, True.intro⟩, step55654⟩, step55655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11367 : Forces 13 101 8 [1,3,0,2,0,0,7,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step25120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25121⟩, True.intro⟩, step25122⟩, step25123⟩, True.intro⟩, step25124⟩, step25125⟩, step25126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25127 : Forces 13 101 9 [1,3,0,2,0,0,0,7,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step25128 : Forces 13 101 9 [1,3,8,2,0,0,0,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step25129 : Forces 13 101 9 [1,3,0,2,8,0,0,7,0,0,6,5] [] Required := by
  refine priced 10002 [(175,p 0x32c9894154c8314418834618830c2),(351,p 0x32c9894154c831441882c518828c2),(527,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step25130 : Forces 13 101 9 [1,3,0,2,0,8,0,7,0,0,6,5] [] Required := by
  refine priced 10001 [(625,p 0x32c98941524e622414834518828c2),(417,p 0x32b94941320e61a314824418820c2),(208,p 0x32a92941120e61a314824418820c2),(208,p 0xa52839ce)] ?_
  decide +kernel

theorem step25131 : Forces 13 101 9 [1,3,0,2,0,0,8,7,0,0,6,5] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c9a241482c518828c2),(222,p 0x32b94940949c89a314824418820c2),(444,p 0x195494a089a314824418820c2)] ?_
  decide +kernel

theorem step25132 : Forces 13 101 9 [1,3,0,2,0,0,0,7,8,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x3262923148269a239482c518828c2),(417,p 0x325a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step55656 : Forces 13 101 10 [1,3,0,2,0,0,0,7,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step55657 : Forces 13 101 10 [1,3,9,2,0,0,0,7,0,8,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55658 : Forces 13 101 10 [1,3,0,2,9,0,0,7,0,8,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55659 : Forces 13 101 10 [1,3,0,2,0,9,0,7,0,8,6,5] [] Required := by
  refine priced 16 [(1,p 0xc98941524e622414834518828c2),(1,p 0xb94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step107428 : Forces 13 101 11 [1,3,0,2,0,0,9,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107429 : Forces 13 101 11 [1,3,10,2,0,0,9,7,0,8,6,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step107430 : Forces 13 101 11 [1,3,0,2,10,0,9,7,0,8,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step107431 : Forces 13 101 11 [1,3,0,2,0,10,9,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step107432 : Forces 13 101 11 [1,3,0,2,0,0,9,7,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step55660 : Forces 13 101 10 [1,3,0,2,0,0,9,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step107428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107429⟩, True.intro⟩, step107430⟩, step107431⟩, True.intro⟩, True.intro⟩, step107432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55661 : Forces 13 101 10 [1,3,0,2,0,0,0,7,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step25133 : Forces 13 101 9 [1,3,0,2,0,0,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step55656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55657⟩, True.intro⟩, step55658⟩, step55659⟩, step55660⟩, True.intro⟩, step55661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11368 : Forces 13 101 8 [1,3,0,2,0,0,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step25127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25128⟩, True.intro⟩, step25129⟩, step25130⟩, step25131⟩, True.intro⟩, step25132⟩, step25133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11369 : Forces 13 101 8 [1,3,0,2,0,0,0,0,7,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step25134 : Forces 13 101 9 [1,3,0,2,0,0,0,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step25135 : Forces 13 101 9 [1,3,8,2,0,0,0,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step25136 : Forces 13 101 9 [1,3,0,2,8,0,0,0,0,7,6,5] [] Required := by
  refine priced 10000 [(108,p 0x196534c8314418834618830c2),(752,p 0x196534c831439882c518828c2),(108,p 0x195d344831439882c518828c2),(107,p 0x194d144731439882c518828c2),(215,p 0x1e318c)] ?_
  decide +kernel

theorem step55662 : Forces 13 101 10 [1,3,0,2,0,8,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step55663 : Forces 13 101 10 [1,3,9,2,0,8,0,0,0,7,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55664 : Forces 13 101 10 [1,3,0,2,9,8,0,0,0,7,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55665 : Forces 13 101 10 [1,3,0,2,0,8,9,0,0,7,6,5] [] Required := by
  refine priced 7 [(1,p 0xcaa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step107433 : Forces 13 101 11 [1,3,0,2,0,8,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107434 : Forces 13 101 11 [1,3,10,2,0,8,0,9,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step107435 : Forces 13 101 11 [1,3,0,2,10,8,0,9,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step107436 : Forces 13 101 11 [1,3,0,2,0,8,10,9,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step107437 : Forces 13 101 11 [1,3,0,2,0,8,0,9,10,7,6,5] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step55666 : Forces 13 101 10 [1,3,0,2,0,8,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step107433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107434⟩, True.intro⟩, step107435⟩, True.intro⟩, step107436⟩, True.intro⟩, step107437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55667 : Forces 13 101 10 [1,3,0,2,0,8,0,0,9,7,6,5] [] Required := by
  refine priced 7 [(1,p 0x55320e61e39482c418820c2)] ?_
  decide +kernel

theorem step25137 : Forces 13 101 9 [1,3,0,2,0,8,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step55662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55663⟩, True.intro⟩, step55664⟩, True.intro⟩, step55665⟩, step55666⟩, step55667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55668 : Forces 13 101 10 [1,3,0,2,0,0,8,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step55669 : Forces 13 101 10 [1,3,9,2,0,0,8,0,0,7,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55670 : Forces 13 101 10 [1,3,0,2,9,0,8,0,0,7,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step55671 : Forces 13 101 10 [1,3,0,2,0,9,8,0,0,7,6,5] [] Required := by
  refine priced 7 [(1,p 0xcaa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step107438 : Forces 13 101 11 [1,3,0,2,0,0,8,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107439 : Forces 13 101 11 [1,3,10,2,0,0,8,9,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step107440 : Forces 13 101 11 [1,3,0,2,10,0,8,9,0,7,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step107441 : Forces 13 101 11 [1,3,0,2,0,10,8,9,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step107442 : Forces 13 101 11 [1,3,0,2,0,0,8,9,10,7,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step55672 : Forces 13 101 10 [1,3,0,2,0,0,8,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step107438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107439⟩, True.intro⟩, step107440⟩, step107441⟩, True.intro⟩, True.intro⟩, step107442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55673 : Forces 13 101 10 [1,3,0,2,0,0,8,0,9,7,6,5] [] Required := by
  refine priced 7 [(1,p 0x54941c89e39482c418820c2)] ?_
  decide +kernel

theorem step25138 : Forces 13 101 9 [1,3,0,2,0,0,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step55668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55669⟩, True.intro⟩, step55670⟩, step55671⟩, True.intro⟩, step55672⟩, step55673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55674 : Forces 13 101 10 [1,3,0,2,0,0,0,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step55675 : Forces 13 101 10 [1,3,9,2,0,0,0,8,0,7,6,5] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step55676 : Forces 13 101 10 [1,3,0,2,9,0,0,8,0,7,6,5] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step107443 : Forces 13 101 11 [1,3,0,2,0,9,0,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107444 : Forces 13 101 11 [1,3,10,2,0,9,0,8,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step107445 : Forces 13 101 11 [1,3,0,2,10,9,0,8,0,7,6,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0992730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step107446 : Forces 13 101 11 [1,3,0,2,0,9,10,8,0,7,6,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step107447 : Forces 13 101 11 [1,3,0,2,0,9,0,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step55677 : Forces 13 101 10 [1,3,0,2,0,9,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step107443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107444⟩, True.intro⟩, step107445⟩, True.intro⟩, step107446⟩, True.intro⟩, step107447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107448 : Forces 13 101 11 [1,3,0,2,0,0,9,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step107449 : Forces 13 101 11 [1,3,10,2,0,0,9,8,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step107450 : Forces 13 101 11 [1,3,0,2,10,0,9,8,0,7,6,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step261964 : Forces 13 101 13 [1,3,0,2,0,10,9,8,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step261965 : Forces 13 101 13 [1,3,12,2,0,10,9,8,0,7,6,5] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step261966 : Forces 13 101 13 [1,3,0,2,12,10,9,8,0,7,6,5] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step261967 : Forces 13 101 13 [1,3,0,2,0,10,9,8,12,7,6,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step173690 : Forces 13 101 12 [1,3,0,2,0,10,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step261964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261965⟩, True.intro⟩, step261966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107451 : Forces 13 101 11 [1,3,0,2,0,10,9,8,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step173690
  decide +kernel

theorem step107452 : Forces 13 101 11 [1,3,0,2,0,0,9,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step55678 : Forces 13 101 10 [1,3,0,2,0,0,9,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step107448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107449⟩, True.intro⟩, step107450⟩, step107451⟩, True.intro⟩, True.intro⟩, step107452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55679 : Forces 13 101 10 [1,3,0,2,0,0,0,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step25139 : Forces 13 101 9 [1,3,0,2,0,0,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step55674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55675⟩, True.intro⟩, step55676⟩, step55677⟩, step55678⟩, True.intro⟩, step55679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25140 : Forces 13 101 9 [1,3,0,2,0,0,0,0,8,7,6,5] [] Required := by
  refine priced 10004 [(455,p 0xcaa9a241482c518828c2),(227,p 0xaa689e39482c518820c2),(227,p 0xaa689e394824418820c2),(455,p 0x9a289a314824418820c2)] ?_
  decide +kernel

theorem step11370 : Forces 13 101 8 [1,3,0,2,0,0,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step25134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25135⟩, True.intro⟩, step25136⟩, step25137⟩, step25138⟩, step25139⟩, step25140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4605 : Forces 13 101 7 [1,3,0,2,0,0,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step11363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11364⟩, True.intro⟩, step11365⟩, step11366⟩, step11367⟩, step11368⟩, step11369⟩, step11370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1620 : Forces 13 101 6 [1,3,0,2,0,0,0,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step4597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4598⟩, True.intro⟩, step4599⟩, step4600⟩, step4601⟩, step4602⟩, step4603⟩, step4604⟩, step4605⟩, True.intro⟩
  decide +kernel

theorem step440 : Forces 13 101 5 [1,3,0,2,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step1611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1612⟩, True.intro⟩, step1613⟩, step1614⟩, step1615⟩, step1616⟩, step1617⟩, step1618⟩, step1619⟩, step1620⟩
  decide +kernel

theorem step93 : Forces 13 101 4 [1,3,0,2,0,0,0,0,0,0,0,0] [] Required := by
  refine advance 0 2 ?_ step440
  decide +kernel

theorem step94 : Forces 13 101 4 [1,0,3,2,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10004 [(198,p 0xcb2cb2cb2ba2414820a31a3082),(39,p 0xcb2cb2cae99e39481ca3162882),(237,p 0xcb2cb2baa89e314818a3162882),(40,p 0xcb2cb2ba689e314818a3122082),(277,p 0xcb2cb29a689e314814a3122082),(39,p 0xcb2cb29a689a314814a3122082),(296,p 0xcb2caa9a289a294814a3122082),(317,p 0x6596554d144d14a4122082)] ?_
  decide +kernel

theorem step95 : Forces 13 101 4 [1,0,0,2,3,0,0,0,0,0,0,0] [] Required := by
  refine priced 10000 [(270,p 0xcb2cb2cae990628831079a3082),(361,p 0xcb2cb2ca699062873105962882),(270,p 0xcb2cb2ca689062873105962882),(90,p 0xcb2cb29a688e62873105962882),(180,p 0xcb2c92948f18c60a1082),(30,p 0xcb262941ce70a1082),(180,p 0xcb252941ce70a1082)] ?_
  decide +kernel

end Pure13L101
