import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20577 : Forces 13 101 8 [4,1,0,3,0,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step20578 : Forces 13 101 8 [4,1,7,3,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step20579 : Forces 13 101 8 [4,1,0,3,7,0,0,6,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step20580 : Forces 13 101 8 [4,1,0,3,0,7,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb2c98941524e622414834618828c2),(588,p 0xcb2b94941320e61a314824418820c2),(589,p 0x64a52839ce)] ?_
  decide +kernel

theorem step20581 : Forces 13 101 8 [4,1,0,3,0,0,7,6,0,0,0,2] [] Required := by
  refine priced 9999 [(769,p 0xcb2c98940a49c9a241482c518828c2),(513,p 0x6595494a089a294824418820c2),(256,p 0x64a528318c)] ?_
  decide +kernel

theorem step20582 : Forces 13 101 8 [4,1,0,3,0,0,0,6,7,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb2629231482a9a239482c518828c2),(588,p 0xcb2629229482699e31482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step47260 : Forces 13 101 9 [4,1,0,3,0,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47261 : Forces 13 101 9 [4,1,8,3,0,0,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step47262 : Forces 13 101 9 [4,1,0,3,8,0,0,6,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47263 : Forces 13 101 9 [4,1,0,3,0,8,0,6,0,7,0,2] [] Required := by
  refine priced 51 [(2,p 0x64c5a8c98941928e622414834618828c2),(1,p 0x64c5a8c98941524e622414834618828c2),(3,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step47264 : Forces 13 101 9 [4,1,0,3,0,0,8,6,0,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c98940a49c9a241482c518828c2),(333,p 0x64c5a8a94940949c89a314824418820c2),(333,p 0x3262d45494a089a314824418820c2)] ?_
  decide +kernel

theorem step47265 : Forces 13 101 9 [4,1,0,3,0,0,0,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step97114 : Forces 13 101 10 [4,1,0,3,0,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step97115 : Forces 13 101 10 [4,1,9,3,0,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97116 : Forces 13 101 10 [4,1,0,3,9,0,0,6,0,7,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc9894154c8314418834618830c2),(334,p 0xc9894134c831439882c518828c2),(333,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step249299 : Forces 13 101 12 [4,1,0,3,0,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249300 : Forces 13 101 12 [4,1,11,3,0,9,0,6,0,7,8,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249301 : Forces 13 101 12 [4,1,0,3,11,9,0,6,0,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step249302 : Forces 13 101 12 [4,1,0,3,0,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249303 : Forces 13 101 12 [4,1,0,3,0,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162822 : Forces 13 101 11 [4,1,0,3,0,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step249299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249300⟩, True.intro⟩, step249301⟩, True.intro⟩, step249302⟩, True.intro⟩, step249303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97117 : Forces 13 101 10 [4,1,0,3,0,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step162822
  decide +kernel

theorem step97118 : Forces 13 101 10 [4,1,0,3,0,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97119 : Forces 13 101 10 [4,1,0,3,0,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step47266 : Forces 13 101 9 [4,1,0,3,0,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step97114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97115⟩, True.intro⟩, step97116⟩, step97117⟩, step97118⟩, True.intro⟩, step97119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20583 : Forces 13 101 8 [4,1,0,3,0,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step47260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47261⟩, True.intro⟩, step47262⟩, step47263⟩, step47264⟩, True.intro⟩, step47265⟩, True.intro⟩, step47266⟩, True.intro⟩
  decide +kernel

theorem step47267 : Forces 13 101 9 [4,1,0,3,0,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47268 : Forces 13 101 9 [4,1,8,3,0,0,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47269 : Forces 13 101 9 [4,1,0,3,8,0,0,6,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x32c9894134c831439882c518828c2),(741,p 0x32c96941344831439882c518828c2),(370,p 0x1725291e318c)] ?_
  decide +kernel

theorem step162823 : Forces 13 101 11 [4,1,0,3,0,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162824 : Forces 13 101 11 [4,1,10,3,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step162825 : Forces 13 101 11 [4,1,0,3,10,8,0,6,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step249304 : Forces 13 101 12 [4,1,0,3,0,8,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249305 : Forces 13 101 12 [4,1,11,3,0,8,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249306 : Forces 13 101 12 [4,1,0,3,11,8,10,6,0,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step249307 : Forces 13 101 12 [4,1,0,3,0,8,10,6,11,0,7,2] [] Required := by
  refine priced 9999 [(385,p 0x64c524629029472241482c518828c2),(384,p 0x64c524629029472239482c518820c2),(577,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step249308 : Forces 13 101 12 [4,1,0,3,0,8,10,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step162826 : Forces 13 101 11 [4,1,0,3,0,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step249304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249305⟩, True.intro⟩, step249306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249307⟩, step249308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162827 : Forces 13 101 11 [4,1,0,3,0,8,0,6,10,0,7,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a41524e622414834618828c2),(384,p 0x19314918a41524e61e39482c518828c2),(385,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step249309 : Forces 13 101 12 [4,1,0,3,0,8,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249310 : Forces 13 101 12 [4,1,11,3,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step249311 : Forces 13 101 12 [4,1,0,3,11,8,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249312 : Forces 13 101 12 [4,1,0,3,0,8,11,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249313 : Forces 13 101 12 [4,1,0,3,0,8,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step162828 : Forces 13 101 11 [4,1,0,3,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step249309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249310⟩, True.intro⟩, step249311⟩, True.intro⟩, step249312⟩, True.intro⟩, step249313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97120 : Forces 13 101 10 [4,1,0,3,0,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step162823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162824⟩, True.intro⟩, step162825⟩, True.intro⟩, step162826⟩, True.intro⟩, step162827⟩, step162828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47270 : Forces 13 101 9 [4,1,0,3,0,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97120
  decide +kernel

theorem step162829 : Forces 13 101 11 [4,1,0,3,0,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162830 : Forces 13 101 11 [4,1,10,3,0,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 14 ?_
  decide +kernel

theorem step162831 : Forces 13 101 11 [4,1,0,3,10,0,8,6,0,0,7,2] [] Required := by
  refine priced 10000 [(370,p 0x1964c4a04a4e4c831441882c518828c2),(371,p 0x1964c4a04a4e4c831439882c518828c2),(370,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step249314 : Forces 13 101 12 [4,1,0,3,0,10,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249315 : Forces 13 101 12 [4,1,11,3,0,10,8,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step249316 : Forces 13 101 12 [4,1,0,3,11,10,8,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step249317 : Forces 13 101 12 [4,1,0,3,0,10,8,6,11,0,7,2] [] Required := by
  refine priced 9999 [(385,p 0x64c524629029472241482c518828c2),(384,p 0x64c524629029472239482c518820c2),(577,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step249318 : Forces 13 101 12 [4,1,0,3,0,10,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step162832 : Forces 13 101 11 [4,1,0,3,0,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step249314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249315⟩, True.intro⟩, step249316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249317⟩, step249318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162833 : Forces 13 101 11 [4,1,0,3,0,0,8,6,10,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step249319 : Forces 13 101 12 [4,1,0,3,0,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249320 : Forces 13 101 12 [4,1,11,3,0,0,8,6,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step249321 : Forces 13 101 12 [4,1,0,3,11,0,8,6,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step249322 : Forces 13 101 12 [4,1,0,3,0,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249323 : Forces 13 101 12 [4,1,0,3,0,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step162834 : Forces 13 101 11 [4,1,0,3,0,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step249319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249320⟩, True.intro⟩, step249321⟩, step249322⟩, True.intro⟩, True.intro⟩, step249323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97121 : Forces 13 101 10 [4,1,0,3,0,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step162829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162830⟩, True.intro⟩, step162831⟩, step162832⟩, True.intro⟩, True.intro⟩, step162833⟩, step162834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47271 : Forces 13 101 9 [4,1,0,3,0,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97121
  decide +kernel

theorem step47272 : Forces 13 101 9 [4,1,0,3,0,0,0,6,8,0,7,2] [] Required := by
  refine priced 10002 [(27,p 0x32629231482a9a2394834618830c2),(826,p 0x3262923148269a239482c518828c2),(320,p 0x32629229482699a314824418820c2),(54,p 0x294a22796294824418820c2),(213,p 0x1e318c)] ?_
  decide +kernel

theorem step162835 : Forces 13 101 11 [4,1,0,3,0,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162836 : Forces 13 101 11 [4,1,10,3,0,0,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162837 : Forces 13 101 11 [4,1,0,3,10,0,0,6,0,8,7,2] [] Required := by
  refine priced 10001 [(398,p 0xc9894154c8314418834618828c2),(50,p 0xc989415448314418834618828c2),(448,p 0xc98941544831441882c518828c2),(49,p 0xc98941344831431882c518828c2),(100,p 0x4c94a089e318a24418820c2)] ?_
  decide +kernel

theorem step249324 : Forces 13 101 12 [4,1,0,3,0,10,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249325 : Forces 13 101 12 [4,1,11,3,0,10,0,6,0,8,7,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249326 : Forces 13 101 12 [4,1,0,3,11,10,0,6,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step249327 : Forces 13 101 12 [4,1,0,3,0,10,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249328 : Forces 13 101 12 [4,1,0,3,0,10,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162838 : Forces 13 101 11 [4,1,0,3,0,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step249324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249325⟩, True.intro⟩, step249326⟩, True.intro⟩, step249327⟩, True.intro⟩, step249328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249329 : Forces 13 101 12 [4,1,0,3,0,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249330 : Forces 13 101 12 [4,1,11,3,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249331 : Forces 13 101 12 [4,1,0,3,11,0,10,6,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step346458 : Forces 13 101 13 [4,1,0,3,0,11,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346459 : Forces 13 101 13 [4,1,12,3,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346460 : Forces 13 101 13 [4,1,0,3,12,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step346461 : Forces 13 101 13 [4,1,0,3,0,11,10,6,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step249332 : Forces 13 101 12 [4,1,0,3,0,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step346458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346459⟩, True.intro⟩, step346460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249333 : Forces 13 101 12 [4,1,0,3,0,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162839 : Forces 13 101 11 [4,1,0,3,0,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step249329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249330⟩, True.intro⟩, step249331⟩, step249332⟩, True.intro⟩, True.intro⟩, step249333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162840 : Forces 13 101 11 [4,1,0,3,0,0,0,6,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step97122 : Forces 13 101 10 [4,1,0,3,0,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162836⟩, True.intro⟩, step162837⟩, step162838⟩, step162839⟩, True.intro⟩, step162840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47273 : Forces 13 101 9 [4,1,0,3,0,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97122
  decide +kernel

theorem step20584 : Forces 13 101 8 [4,1,0,3,0,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step47267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47268⟩, True.intro⟩, step47269⟩, step47270⟩, step47271⟩, True.intro⟩, step47272⟩, step47273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9225 : Forces 13 101 7 [4,1,0,3,0,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step20577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20578⟩, True.intro⟩, step20579⟩, step20580⟩, step20581⟩, True.intro⟩, step20582⟩, step20583⟩, step20584⟩, True.intro⟩
  decide +kernel

theorem step9226 : Forces 13 101 7 [4,1,0,3,0,0,0,0,6,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0x1964c524baa99e39482c518828c2),(588,p 0x1964c524ba699e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

end Pure13L101
