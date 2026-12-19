import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20665 : Forces 13 101 8 [4,1,0,0,0,3,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20666 : Forces 13 101 8 [4,1,7,0,0,3,0,6,0,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0xcb2c98941524e62268c41862083102),(217,p 0xcb2a94941120e61e58841842082102),(435,p 0xcb2a94941120e61a58841842082102),(217,p 0xcb2a92941120e61a58841842082102),(435,p 0xcaa99294111ce61a2108),(1087,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step47395 : Forces 13 101 9 [4,1,0,7,0,3,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47396 : Forces 13 101 9 [4,1,8,7,0,3,0,6,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step47397 : Forces 13 101 9 [4,1,0,7,8,3,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step47398 : Forces 13 101 9 [4,1,0,7,0,3,8,6,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x325294)] ?_
  decide +kernel

theorem step47399 : Forces 13 101 9 [4,1,0,7,0,3,0,6,8,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step47400 : Forces 13 101 9 [4,1,0,7,0,3,0,6,0,8,0,2] [] Required := by
  refine priced 10005 [(143,p 0x64c5a8c98941528e622414834618830c2),(286,p 0x64c5a8c98941528e622414834618828c2),(571,p 0x64c5a8c94941320e61e314824418820c2),(286,p 0x64c5a8a92941120e61e314824418820c2)] ?_
  decide +kernel

theorem step97278 : Forces 13 101 10 [4,1,0,7,0,3,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97279 : Forces 13 101 10 [4,1,9,7,0,3,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97280 : Forces 13 101 10 [4,1,0,7,9,3,0,6,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834618828c2),(1,p 0x1964c4a0990730839439c82c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step97281 : Forces 13 101 10 [4,1,0,7,0,3,9,6,0,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x1964a4a04a4e252622394824418820c2),(834,p 0xcaa4a5025271e314824418820c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step97282 : Forces 13 101 10 [4,1,0,7,0,3,0,6,9,0,8,2] [] Required := by
  refine priced 102 [(3,p 0x19314918a41528e622414834618830c2),(2,p 0x19314918a41524e622394834618830c2),(6,p 0x19314914a41324e61e314824418820c2),(1,p 0x19314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step249745 : Forces 13 101 12 [4,1,0,7,0,3,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249746 : Forces 13 101 12 [4,1,11,7,0,3,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step249747 : Forces 13 101 12 [4,1,0,7,11,3,0,6,0,9,8,2] [] Required := by
  refine priced 9996 [(185,p 0x64c4a0c98730a39449c834618830c2),(648,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step249748 : Forces 13 101 12 [4,1,0,7,0,3,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249749 : Forces 13 101 12 [4,1,0,7,0,3,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163106 : Forces 13 101 11 [4,1,0,7,0,3,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step249745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249746⟩, True.intro⟩, step249747⟩, True.intro⟩, step249748⟩, True.intro⟩, step249749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97283 : Forces 13 101 10 [4,1,0,7,0,3,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step163106
  decide +kernel

theorem step47401 : Forces 13 101 9 [4,1,0,7,0,3,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step97278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97279⟩, True.intro⟩, step97280⟩, True.intro⟩, step97281⟩, True.intro⟩, step97282⟩, step97283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20667 : Forces 13 101 8 [4,1,0,7,0,3,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step47395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47396⟩, True.intro⟩, step47397⟩, True.intro⟩, step47398⟩, True.intro⟩, step47399⟩, step47400⟩, step47401⟩, True.intro⟩
  decide +kernel

theorem step20668 : Forces 13 101 8 [4,1,0,0,7,3,0,6,0,0,0,2] [] Required := by
  refine priced 10004 [(690,p 0xcb2c98941528e612729134618830c2),(344,p 0x6594c94a088e73091c318818c2),(345,p 0x65525290e18c4),(1035,p 0x325294)] ?_
  decide +kernel

theorem step20669 : Forces 13 101 8 [4,1,0,0,0,3,7,6,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20670 : Forces 13 101 8 [4,1,0,0,0,3,0,6,7,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step47402 : Forces 13 101 9 [4,1,0,0,0,3,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47403 : Forces 13 101 9 [4,1,8,0,0,3,0,6,0,7,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step97284 : Forces 13 101 10 [4,1,0,8,0,3,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97285 : Forces 13 101 10 [4,1,9,8,0,3,0,6,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97286 : Forces 13 101 10 [4,1,0,8,9,3,0,6,0,7,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97287 : Forces 13 101 10 [4,1,0,8,0,3,9,6,0,7,0,2] [] Required := by
  refine priced 9998 [(526,p 0x3262d464c4a05a4e292622414834618828c2),(351,p 0x19316a2e525025271e314824418820c2),(351,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step97288 : Forces 13 101 10 [4,1,0,8,0,3,0,6,9,7,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step163107 : Forces 13 101 11 [4,1,0,8,0,3,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163108 : Forces 13 101 11 [4,1,10,8,0,3,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163109 : Forces 13 101 11 [4,1,0,8,10,3,0,6,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step163110 : Forces 13 101 11 [4,1,0,8,0,3,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step163111 : Forces 13 101 11 [4,1,0,8,0,3,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step97289 : Forces 13 101 10 [4,1,0,8,0,3,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step163107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163108⟩, True.intro⟩, step163109⟩, True.intro⟩, step163110⟩, True.intro⟩, step163111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47404 : Forces 13 101 9 [4,1,0,8,0,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step97284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97285⟩, True.intro⟩, step97286⟩, True.intro⟩, step97287⟩, True.intro⟩, step97288⟩, True.intro⟩, step97289⟩, True.intro⟩
  decide +kernel

theorem step97290 : Forces 13 101 10 [4,1,0,0,8,3,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97291 : Forces 13 101 10 [4,1,9,0,8,3,0,6,0,7,0,2] [] Required := by
  refine priced 9998 [(735,p 0x3262d464c4a0a92730839478c41862083102),(294,p 0xc5ac4a524473982108),(147,p 0x316b12948739c2108),(1471,p 0x18b5894a439ce),(147,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step97292 : Forces 13 101 10 [4,1,0,9,8,3,0,6,0,7,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97293 : Forces 13 101 10 [4,1,0,0,8,3,9,6,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97294 : Forces 13 101 10 [4,1,0,0,8,3,0,6,9,7,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step97295 : Forces 13 101 10 [4,1,0,0,8,3,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step47405 : Forces 13 101 9 [4,1,0,0,8,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step97290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97291⟩, step97292⟩, True.intro⟩, True.intro⟩, step97293⟩, True.intro⟩, step97294⟩, True.intro⟩, step97295⟩, True.intro⟩
  decide +kernel

theorem step47406 : Forces 13 101 9 [4,1,0,0,0,3,8,6,0,7,0,2] [] Required := by
  refine priced 9996 [(312,p 0x64c5a8c98940c49c624c4d13c718830c2),(235,p 0x64c5a8c94940949c4a4c44d24418820c2),(703,p 0x19316a2a4a503cb24418818c2),(234,p 0x19316a2a4a503491c318818c2),(547,p 0xc5ac2108)] ?_
  decide +kernel

theorem step47407 : Forces 13 101 9 [4,1,0,0,0,3,0,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97296 : Forces 13 101 10 [4,1,0,0,0,3,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97297 : Forces 13 101 10 [4,1,9,0,0,3,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step249750 : Forces 13 101 12 [4,1,0,9,0,3,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249751 : Forces 13 101 12 [4,1,11,9,0,3,0,6,0,7,8,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step249752 : Forces 13 101 12 [4,1,0,9,11,3,0,6,0,7,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step249753 : Forces 13 101 12 [4,1,0,9,0,3,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249754 : Forces 13 101 12 [4,1,0,9,0,3,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step163112 : Forces 13 101 11 [4,1,0,9,0,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step249750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249751⟩, True.intro⟩, step249752⟩, True.intro⟩, step249753⟩, True.intro⟩, step249754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97298 : Forces 13 101 10 [4,1,0,9,0,3,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163112
  decide +kernel

theorem step249755 : Forces 13 101 12 [4,1,0,0,9,3,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249756 : Forces 13 101 12 [4,1,11,0,9,3,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249757 : Forces 13 101 12 [4,1,0,11,9,3,0,6,0,7,8,2] [] Required := by
  refine priced 10002 [(652,p 0x64c4a0a94730939441c834618830c2),(145,p 0x64c4a0990730839439c834618830c2),(73,p 0x2a4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step249758 : Forces 13 101 12 [4,1,0,0,9,3,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249759 : Forces 13 101 12 [4,1,0,0,9,3,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step163113 : Forces 13 101 11 [4,1,0,0,9,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step249755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249756⟩, step249757⟩, True.intro⟩, True.intro⟩, step249758⟩, True.intro⟩, step249759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97299 : Forces 13 101 10 [4,1,0,0,9,3,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163113
  decide +kernel

theorem step97300 : Forces 13 101 10 [4,1,0,0,0,3,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97301 : Forces 13 101 10 [4,1,0,0,0,3,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step47408 : Forces 13 101 9 [4,1,0,0,0,3,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step97296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97297⟩, step97298⟩, step97299⟩, True.intro⟩, step97300⟩, True.intro⟩, step97301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20671 : Forces 13 101 8 [4,1,0,0,0,3,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step47402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47403⟩, step47404⟩, step47405⟩, True.intro⟩, step47406⟩, True.intro⟩, step47407⟩, True.intro⟩, step47408⟩, True.intro⟩
  decide +kernel

theorem step47409 : Forces 13 101 9 [4,1,0,0,0,3,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47410 : Forces 13 101 9 [4,1,8,0,0,3,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step163114 : Forces 13 101 11 [4,1,0,8,0,3,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163115 : Forces 13 101 11 [4,1,10,8,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163116 : Forces 13 101 11 [4,1,0,8,10,3,0,6,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step249760 : Forces 13 101 12 [4,1,0,8,0,3,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249761 : Forces 13 101 12 [4,1,11,8,0,3,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249762 : Forces 13 101 12 [4,1,0,8,11,3,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step249763 : Forces 13 101 12 [4,1,0,8,0,3,10,6,11,0,7,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c520528e294626414834618830c2),(778,p 0x32629229481e314824418820c2),(222,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step346762 : Forces 13 101 13 [4,1,0,8,0,3,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346763 : Forces 13 101 13 [4,1,12,8,0,3,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step346764 : Forces 13 101 13 [4,1,0,8,12,3,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step346765 : Forces 13 101 13 [4,1,0,8,0,3,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step249764 : Forces 13 101 12 [4,1,0,8,0,3,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step346762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346763⟩, True.intro⟩, step346764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163117 : Forces 13 101 11 [4,1,0,8,0,3,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step249760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249761⟩, True.intro⟩, step249762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249763⟩, step249764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249765 : Forces 13 101 12 [4,1,0,8,0,3,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249766 : Forces 13 101 12 [4,1,11,8,0,3,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step249767 : Forces 13 101 12 [4,1,0,8,11,3,0,6,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step249768 : Forces 13 101 12 [4,1,0,8,0,3,11,6,10,0,7,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c520528e294626414834618830c2),(778,p 0x32629229481e314824418820c2),(222,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step249769 : Forces 13 101 12 [4,1,0,8,0,3,0,6,10,11,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step163118 : Forces 13 101 11 [4,1,0,8,0,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step249765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249766⟩, True.intro⟩, step249767⟩, True.intro⟩, step249768⟩, True.intro⟩, True.intro⟩, step249769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249770 : Forces 13 101 12 [4,1,0,8,0,3,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249771 : Forces 13 101 12 [4,1,11,8,0,3,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step249772 : Forces 13 101 12 [4,1,0,8,11,3,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step249773 : Forces 13 101 12 [4,1,0,8,0,3,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step249774 : Forces 13 101 12 [4,1,0,8,0,3,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163119 : Forces 13 101 11 [4,1,0,8,0,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step249770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249771⟩, True.intro⟩, step249772⟩, True.intro⟩, step249773⟩, True.intro⟩, step249774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97302 : Forces 13 101 10 [4,1,0,8,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step163114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163115⟩, True.intro⟩, step163116⟩, True.intro⟩, step163117⟩, True.intro⟩, step163118⟩, step163119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47411 : Forces 13 101 9 [4,1,0,8,0,3,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97302
  decide +kernel

theorem step163120 : Forces 13 101 11 [4,1,0,0,8,3,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163121 : Forces 13 101 11 [4,1,10,0,8,3,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step163122 : Forces 13 101 11 [4,1,0,10,8,3,0,6,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step163123 : Forces 13 101 11 [4,1,0,0,8,3,10,6,0,0,7,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step346766 : Forces 13 101 13 [4,1,0,0,8,3,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step346767 : Forces 13 101 13 [4,1,12,0,8,3,0,6,10,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939478c41862083102),(385,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step346768 : Forces 13 101 13 [4,1,0,12,8,3,0,6,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834618828c2),(527,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step346769 : Forces 13 101 13 [4,1,0,0,8,3,12,6,10,0,7,2] [] Required := by
  refine priced 10002 [(96,p 0xc98a48c520628e314614a2933c718838c2),(385,p 0x64c5246290294714a3113c718830c2),(1057,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step402788 : Forces 13 101 14 [4,1,0,0,8,3,0,6,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step444249 : Forces 13 101 16 [4,1,13,0,8,3,0,6,10,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step444250 : Forces 13 101 16 [4,1,13,15,8,3,0,6,10,12,7,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step444251 : Forces 13 101 16 [4,1,13,0,8,3,15,6,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step431547 : Forces 13 101 15 [4,1,13,0,8,3,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step444249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444250⟩, True.intro⟩, True.intro⟩, step444251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402789 : Forces 13 101 14 [4,1,13,0,8,3,0,6,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step431547
  decide +kernel

theorem step402790 : Forces 13 101 14 [4,1,0,13,8,3,0,6,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402791 : Forces 13 101 14 [4,1,0,0,8,3,13,6,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step346770 : Forces 13 101 13 [4,1,0,0,8,3,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step402788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402789⟩, step402790⟩, True.intro⟩, True.intro⟩, step402791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249775 : Forces 13 101 12 [4,1,0,0,8,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step346766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346767⟩, step346768⟩, True.intro⟩, True.intro⟩, step346769⟩, True.intro⟩, True.intro⟩, step346770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163124 : Forces 13 101 11 [4,1,0,0,8,3,0,6,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step249775
  decide +kernel

theorem step346771 : Forces 13 101 13 [4,1,0,0,8,3,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step346772 : Forces 13 101 13 [4,1,12,0,8,3,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346773 : Forces 13 101 13 [4,1,0,12,8,3,0,6,0,10,7,2] [] Required := by
  refine priced 9998 [(417,p 0x64c4a0b94730939441c834618830c2),(416,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step346774 : Forces 13 101 13 [4,1,0,0,8,3,12,6,0,10,7,2] [] Required := by
  refine priced 9999 [(588,p 0x64c4a0524e252612929134618828c2),(588,p 0xa92940b1c318818c2),(589,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step402792 : Forces 13 101 14 [4,1,0,0,8,3,0,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step402793 : Forces 13 101 14 [4,1,13,0,8,3,0,6,12,10,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step402794 : Forces 13 101 14 [4,1,0,13,8,3,0,6,12,10,7,2] [] Required := by
  refine priced 9996 [(208,p 0xc94730939441c834618830c2),(625,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step402795 : Forces 13 101 14 [4,1,0,0,8,3,13,6,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step346775 : Forces 13 101 13 [4,1,0,0,8,3,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step402792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402793⟩, step402794⟩, True.intro⟩, True.intro⟩, step402795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249776 : Forces 13 101 12 [4,1,0,0,8,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step346771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346772⟩, step346773⟩, True.intro⟩, True.intro⟩, step346774⟩, True.intro⟩, step346775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163125 : Forces 13 101 11 [4,1,0,0,8,3,0,6,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step249776
  decide +kernel

theorem step97303 : Forces 13 101 10 [4,1,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step163120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163121⟩, step163122⟩, True.intro⟩, True.intro⟩, step163123⟩, True.intro⟩, step163124⟩, step163125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47412 : Forces 13 101 9 [4,1,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97303
  decide +kernel

theorem step47413 : Forces 13 101 9 [4,1,0,0,0,3,8,6,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x32c94940949c4a4c44d24418820c2),(370,p 0x32a92940949c4a4c44d24418820c2),(1111,p 0xca64a5034b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step163126 : Forces 13 101 11 [4,1,0,0,0,3,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step346776 : Forces 13 101 13 [4,1,10,0,0,3,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step346777 : Forces 13 101 13 [4,1,10,12,0,3,0,6,8,0,7,2] [] Required := by
  refine priced 10003 [(488,p 0xc98a48c520992731118a40c51862882942),(732,p 0x19314914a41324e61e3148),(487,p 0x52943c7398314a)] ?_
  decide +kernel

theorem step346778 : Forces 13 101 13 [4,1,10,0,12,3,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step346779 : Forces 13 101 13 [4,1,10,0,0,3,12,6,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step346780 : Forces 13 101 13 [4,1,10,0,0,3,0,6,8,12,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(1428,p 0xf1ce61a2108),(1429,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step249777 : Forces 13 101 12 [4,1,10,0,0,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step346776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346777⟩, step346778⟩, True.intro⟩, step346779⟩, True.intro⟩, True.intro⟩, step346780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163127 : Forces 13 101 11 [4,1,10,0,0,3,0,6,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step249777
  decide +kernel

theorem step163128 : Forces 13 101 11 [4,1,0,10,0,3,0,6,8,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x19314918a41524e622394834618828c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step163129 : Forces 13 101 11 [4,1,0,0,10,3,0,6,8,0,7,2] [] Required := by
  refine priced 10005 [(538,p 0x19314918a41524e612728f34618830c2),(484,p 0x19314918a41324e610728d24418820c2),(107,p 0xa52878e73091c318818c2),(161,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step163130 : Forces 13 101 11 [4,1,0,0,0,3,10,6,8,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163131 : Forces 13 101 11 [4,1,0,0,0,3,0,6,8,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97304 : Forces 13 101 10 [4,1,0,0,0,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step163126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163127⟩, step163128⟩, step163129⟩, True.intro⟩, step163130⟩, True.intro⟩, True.intro⟩, step163131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47414 : Forces 13 101 9 [4,1,0,0,0,3,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97304
  decide +kernel

theorem step163132 : Forces 13 101 11 [4,1,0,0,0,3,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163133 : Forces 13 101 11 [4,1,10,0,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step249778 : Forces 13 101 12 [4,1,0,10,0,3,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249779 : Forces 13 101 12 [4,1,11,10,0,3,0,6,0,8,7,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step346781 : Forces 13 101 13 [4,1,0,10,11,3,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346782 : Forces 13 101 13 [4,1,12,10,11,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346783 : Forces 13 101 13 [4,1,0,10,11,3,12,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step346784 : Forces 13 101 13 [4,1,0,10,11,3,0,6,12,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step249780 : Forces 13 101 12 [4,1,0,10,11,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step346781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346783⟩, True.intro⟩, step346784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249781 : Forces 13 101 12 [4,1,0,10,0,3,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249782 : Forces 13 101 12 [4,1,0,10,0,3,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step163134 : Forces 13 101 11 [4,1,0,10,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step249778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249779⟩, True.intro⟩, step249780⟩, True.intro⟩, step249781⟩, True.intro⟩, step249782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249783 : Forces 13 101 12 [4,1,0,0,10,3,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249784 : Forces 13 101 12 [4,1,11,0,10,3,0,6,0,8,7,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0992730839468c41862082902),(357,p 0x2a4a503c73982108),(1786,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step346785 : Forces 13 101 13 [4,1,0,11,10,3,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346786 : Forces 13 101 13 [4,1,12,11,10,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346787 : Forces 13 101 13 [4,1,0,11,10,3,12,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step431548 : Forces 13 101 15 [4,1,0,11,10,3,0,6,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431549 : Forces 13 101 15 [4,1,14,11,10,3,0,6,12,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431550 : Forces 13 101 15 [4,1,0,11,10,3,14,6,12,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step402796 : Forces 13 101 14 [4,1,0,11,10,3,0,6,12,8,7,2] [] Required := by
  refine splitGap ?_ step431548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346788 : Forces 13 101 13 [4,1,0,11,10,3,0,6,12,8,7,2] [] Required := by
  refine advance 4 6 ?_ step402796
  decide +kernel

theorem step249785 : Forces 13 101 12 [4,1,0,11,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step346785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346787⟩, True.intro⟩, step346788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249786 : Forces 13 101 12 [4,1,0,0,10,3,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249787 : Forces 13 101 12 [4,1,0,0,10,3,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step163135 : Forces 13 101 11 [4,1,0,0,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step249783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249784⟩, step249785⟩, True.intro⟩, True.intro⟩, step249786⟩, True.intro⟩, step249787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163136 : Forces 13 101 11 [4,1,0,0,0,3,10,6,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a48e18c4)] ?_
  decide +kernel

theorem step163137 : Forces 13 101 11 [4,1,0,0,0,3,0,6,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97305 : Forces 13 101 10 [4,1,0,0,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step163132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163133⟩, step163134⟩, step163135⟩, True.intro⟩, step163136⟩, True.intro⟩, step163137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47415 : Forces 13 101 9 [4,1,0,0,0,3,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97305
  decide +kernel

theorem step20672 : Forces 13 101 8 [4,1,0,0,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step47409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47410⟩, step47411⟩, step47412⟩, True.intro⟩, step47413⟩, True.intro⟩, step47414⟩, step47415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9243 : Forces 13 101 7 [4,1,0,0,0,3,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step20665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20666⟩, step20667⟩, step20668⟩, True.intro⟩, step20669⟩, True.intro⟩, step20670⟩, step20671⟩, step20672⟩, True.intro⟩
  decide +kernel

end Pure13L101
