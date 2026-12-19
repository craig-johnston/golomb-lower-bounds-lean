import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12752 : Forces 13 101 8 [1,4,0,6,0,0,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step12753 : Forces 13 101 8 [1,4,7,6,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0xcb2c9894154d118a40c51852882942),(222,p 0xcb2c9894134d118a40c51852882942),(126,p 0xcb2c96941345118a40a51852882942),(159,p 0xcb2b94941345114a40a51852882942),(601,p 0x6594c94a08a2314a),(32,p 0x6594c94a089a294a),(31,p 0x195494a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step12754 : Forces 13 101 8 [1,4,0,6,7,0,0,2,0,0,0,3] [] Required := by
  refine priced 10005 [(435,p 0xcb2c9894154c8314418834618830c2),(522,p 0xcb2c98941544831439882c518828c2),(86,p 0x32529444631818c6),(87,p 0x19294a22318c),(87,p 0x64a52841ce)] ?_
  decide +kernel

theorem step27923 : Forces 13 101 9 [1,4,0,6,0,7,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step27924 : Forces 13 101 9 [1,4,8,6,0,7,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step27925 : Forces 13 101 9 [1,4,0,6,8,7,0,2,0,0,0,3] [] Required := by
  refine priced 204 [(1,p 0x65964c4a0c96730a39449c844818840c2),(6,p 0x65964c4a0a92730839441c83c618830c2),(12,p 0x65964c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step27926 : Forces 13 101 9 [1,4,0,6,0,7,8,2,0,0,0,3] [] Required := by
  refine priced 10005 [(455,p 0x65964c4a0524e292622414834518828c2),(909,p 0x32caa525025271e314824418820c2),(454,p 0x2e5294)] ?_
  decide +kernel

theorem step27927 : Forces 13 101 9 [1,4,0,6,0,7,0,2,8,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0x659314918a41524e622394834518828c2),(370,p 0x659314918a41524e62231482c518828c2),(185,p 0x657294914a41324e61a294824418820c2)] ?_
  decide +kernel

theorem step59917 : Forces 13 101 10 [1,4,0,6,0,7,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59918 : Forces 13 101 10 [1,4,9,6,0,7,0,2,0,8,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step59919 : Forces 13 101 10 [1,4,0,6,9,7,0,2,0,8,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step59920 : Forces 13 101 10 [1,4,0,6,0,7,9,2,0,8,0,3] [] Required := by
  refine priced 10002 [(192,p 0x3262d464c4a05a4e292622414834618830c2),(193,p 0x3262d464c4a0524e292622414834618830c2),(192,p 0x3262d464c4a0524e292622414834518828c2),(577,p 0x19316a2a525025271a314824418820c2)] ?_
  decide +kernel

theorem step59921 : Forces 13 101 10 [1,4,0,6,0,7,0,2,9,8,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step112468 : Forces 13 101 11 [1,4,0,6,0,7,0,2,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112469 : Forces 13 101 11 [1,4,10,6,0,7,0,2,0,8,9,3] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step112470 : Forces 13 101 11 [1,4,0,6,10,7,0,2,0,8,9,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step112471 : Forces 13 101 11 [1,4,0,6,0,7,10,2,0,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112472 : Forces 13 101 11 [1,4,0,6,0,7,0,2,10,8,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59922 : Forces 13 101 10 [1,4,0,6,0,7,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step112468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112469⟩, True.intro⟩, step112470⟩, True.intro⟩, step112471⟩, True.intro⟩, step112472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27928 : Forces 13 101 9 [1,4,0,6,0,7,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step59917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59918⟩, True.intro⟩, step59919⟩, True.intro⟩, step59920⟩, True.intro⟩, step59921⟩, True.intro⟩, step59922⟩, True.intro⟩
  decide +kernel

theorem step59923 : Forces 13 101 10 [1,4,0,6,0,7,0,2,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59924 : Forces 13 101 10 [1,4,9,6,0,7,0,2,0,0,8,3] [] Required := by
  refine priced 10002 [(426,p 0x1964c4a0992731118a40c51852882942),(212,p 0x6572d282641cc3462902946),(1277,p 0x3299294111ce61a2948),(851,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step59925 : Forces 13 101 10 [1,4,0,6,9,7,0,2,0,0,8,3] [] Required := by
  refine priced 9998 [(385,p 0x1964c4a0b94730939441c834618830c2),(256,p 0x1964c4a0992730839441c834618830c2),(256,p 0x1964b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step59926 : Forces 13 101 10 [1,4,0,6,0,7,9,2,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59927 : Forces 13 101 10 [1,4,0,6,0,7,0,2,9,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step112473 : Forces 13 101 11 [1,4,0,6,0,7,0,2,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112474 : Forces 13 101 11 [1,4,10,6,0,7,0,2,0,9,8,3] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step112475 : Forces 13 101 11 [1,4,0,6,10,7,0,2,0,9,8,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step112476 : Forces 13 101 11 [1,4,0,6,0,7,10,2,0,9,8,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step112477 : Forces 13 101 11 [1,4,0,6,0,7,0,2,10,9,8,3] [] Required := by
  refine priced 10001 [(870,p 0x1324e62239482c518828c2),(260,p 0x1324e61a314824418820c2),(87,p 0x1320e61a294824418820c2),(87,p 0x839c18c6)] ?_
  decide +kernel

theorem step59928 : Forces 13 101 10 [1,4,0,6,0,7,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step112473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112474⟩, True.intro⟩, step112475⟩, True.intro⟩, step112476⟩, True.intro⟩, step112477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27929 : Forces 13 101 9 [1,4,0,6,0,7,0,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step59923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59924⟩, True.intro⟩, step59925⟩, True.intro⟩, step59926⟩, True.intro⟩, step59927⟩, step59928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12755 : Forces 13 101 8 [1,4,0,6,0,7,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27924⟩, True.intro⟩, step27925⟩, True.intro⟩, step27926⟩, True.intro⟩, step27927⟩, step27928⟩, step27929⟩, True.intro⟩
  decide +kernel

theorem step27930 : Forces 13 101 9 [1,4,0,6,0,0,7,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step27931 : Forces 13 101 9 [1,4,8,6,0,0,7,2,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0524e4d118a40c51852882942),(222,p 0x65964c4a04a4e4d118a40c51852882942),(126,p 0x65964b4a04a4e45118a40a51852882942),(159,p 0x6595ca4a04a4e45114a40a51852882942),(601,p 0x19653252822314a),(32,p 0x1965325281a294a),(31,p 0x65525291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step27932 : Forces 13 101 9 [1,4,0,6,8,0,7,2,0,0,0,3] [] Required := by
  refine priced 10001 [(69,p 0x65964c4a0624e549314498844818840c2),(139,p 0x65964c4a0624e54931449882c518828c2),(834,p 0x65964a4a0524e44831439882c518828c2),(625,p 0x2e5294),(2291,p 0x5ad6)] ?_
  decide +kernel

theorem step27933 : Forces 13 101 9 [1,4,0,6,0,8,7,2,0,0,0,3] [] Required := by
  refine priced 10005 [(455,p 0x65964c4a0524e292622414834518828c2),(909,p 0x32caa525025271e314824418820c2),(454,p 0x2e5294)] ?_
  decide +kernel

theorem step27934 : Forces 13 101 9 [1,4,0,6,0,0,7,2,8,0,0,3] [] Required := by
  refine priced 9997 [(88,p 0x659314918a40c51caa6494844718838c2),(487,p 0x659314918a40c51caa239482c518828c2),(280,p 0x659314914a40a51c9a239482c518828c2),(281,p 0x64a528896294824418820c2)] ?_
  decide +kernel

theorem step27935 : Forces 13 101 9 [1,4,0,6,0,0,7,2,0,8,0,3] [] Required := by
  refine priced 9997 [(714,p 0x64c5a8c98940a49c9a2414834518828c2),(397,p 0x64c5a8a94940949c89a294824418820c2),(79,p 0x3262d44c94a089a294824418820c2),(239,p 0xb5ac318c),(2142,p 0x5ad6)] ?_
  decide +kernel

theorem step112478 : Forces 13 101 11 [1,4,0,6,0,0,7,2,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step112479 : Forces 13 101 11 [1,4,10,6,0,0,7,2,0,0,8,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step112480 : Forces 13 101 11 [1,4,0,6,10,0,7,2,0,0,8,3] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step268021 : Forces 13 101 13 [1,4,0,6,0,10,7,2,0,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268022 : Forces 13 101 13 [1,4,12,6,0,10,7,2,0,0,8,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step268023 : Forces 13 101 13 [1,4,0,6,12,10,7,2,0,0,8,3] [] Required := by
  refine priced 10001 [(851,p 0x32c98940a49c4a4c34518828c2),(213,p 0x194c94a04a4e2c418820c2)] ?_
  decide +kernel

theorem step268024 : Forces 13 101 13 [1,4,0,6,0,10,7,2,12,0,8,3] [] Required := by
  refine priced 9998 [(151,p 0xc98a48c520628e294626414834518828c2),(352,p 0x64c5246290294726414834518828c2),(150,p 0x64c524629029472241482c518828c2),(603,p 0x32529229481a294824418820c2)] ?_
  decide +kernel

theorem step357574 : Forces 13 101 14 [1,4,0,6,0,10,7,2,0,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357575 : Forces 13 101 14 [1,4,13,6,0,10,7,2,0,12,8,3] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step357576 : Forces 13 101 14 [1,4,0,6,13,10,7,2,0,12,8,3] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step357577 : Forces 13 101 14 [1,4,0,6,0,10,7,2,13,12,8,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step268025 : Forces 13 101 13 [1,4,0,6,0,10,7,2,0,12,8,3] [] Required := by
  refine splitGap ?_ step357574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357575⟩, True.intro⟩, step357576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180070 : Forces 13 101 12 [1,4,0,6,0,10,7,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step268021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268022⟩, True.intro⟩, step268023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268024⟩, step268025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112481 : Forces 13 101 11 [1,4,0,6,0,10,7,2,0,0,8,3] [] Required := by
  refine advance 10 12 ?_ step180070
  decide +kernel

theorem step112482 : Forces 13 101 11 [1,4,0,6,0,0,7,2,10,0,8,3] [] Required := by
  refine priced 9999 [(333,p 0x19314918a40c51caa641482c518828c2),(500,p 0x19314914a40a51c9a239482c518828c2),(84,p 0x64a52499e294824418820c2),(333,p 0x64a524896294824418820c2)] ?_
  decide +kernel

theorem step268026 : Forces 13 101 13 [1,4,0,6,0,0,7,2,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268027 : Forces 13 101 13 [1,4,12,6,0,0,7,2,0,10,8,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step268028 : Forces 13 101 13 [1,4,0,6,12,0,7,2,0,10,8,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step268029 : Forces 13 101 13 [1,4,0,6,0,12,7,2,0,10,8,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step268030 : Forces 13 101 13 [1,4,0,6,0,0,7,2,12,10,8,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step180071 : Forces 13 101 12 [1,4,0,6,0,0,7,2,0,10,8,3] [] Required := by
  refine splitGap ?_ step268026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268027⟩, True.intro⟩, step268028⟩, step268029⟩, True.intro⟩, True.intro⟩, step268030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112483 : Forces 13 101 11 [1,4,0,6,0,0,7,2,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step180071
  decide +kernel

theorem step59929 : Forces 13 101 10 [1,4,0,6,0,0,7,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step112478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112479⟩, True.intro⟩, step112480⟩, step112481⟩, True.intro⟩, True.intro⟩, step112482⟩, step112483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27936 : Forces 13 101 9 [1,4,0,6,0,0,7,2,0,0,8,3] [] Required := by
  refine advance 6 8 ?_ step59929
  decide +kernel

theorem step12756 : Forces 13 101 8 [1,4,0,6,0,0,7,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27931⟩, True.intro⟩, step27932⟩, step27933⟩, True.intro⟩, True.intro⟩, step27934⟩, step27935⟩, step27936⟩, True.intro⟩
  decide +kernel

theorem step12757 : Forces 13 101 8 [1,4,0,6,0,0,0,2,7,0,0,3] [] Required := by
  refine priced 10001 [(26,p 0xcb26292314832aa6494844618830c2),(775,p 0xcb2629231482a9a2394834518828c2),(181,p 0xcb2629231482a99a31482c418820c2),(103,p 0x64a5289a2294a24418820c2)] ?_
  decide +kernel

theorem step27937 : Forces 13 101 9 [1,4,0,6,0,0,0,2,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step27938 : Forces 13 101 9 [1,4,8,6,0,0,0,2,0,7,0,3] [] Required := by
  refine priced 10001 [(411,p 0x64c5a8c9894154d118a40c51852882942),(222,p 0x64c5a8c9894134d118a40c51852882942),(126,p 0x64c5a8c96941345118a40a51852882942),(159,p 0x64c5a8b94941345114a40a51852882942),(601,p 0x3262d44c94a08a2314a),(32,p 0x3262d44c94a089a294a),(31,p 0x18b5894a489a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step27939 : Forces 13 101 9 [1,4,0,6,8,0,0,2,0,7,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step59930 : Forces 13 101 10 [1,4,0,6,0,8,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59931 : Forces 13 101 10 [1,4,9,6,0,8,0,2,0,7,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step59932 : Forces 13 101 10 [1,4,0,6,9,8,0,2,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step59933 : Forces 13 101 10 [1,4,0,6,0,8,9,2,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e252622414834518828c2),(1,p 0x19316a2a525025271a314824418820c2)] ?_
  decide +kernel

theorem step59934 : Forces 13 101 10 [1,4,0,6,0,8,0,2,9,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step112484 : Forces 13 101 11 [1,4,0,6,0,8,0,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112485 : Forces 13 101 11 [1,4,10,6,0,8,0,2,0,7,9,3] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step112486 : Forces 13 101 11 [1,4,0,6,10,8,0,2,0,7,9,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step112487 : Forces 13 101 11 [1,4,0,6,0,8,10,2,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112488 : Forces 13 101 11 [1,4,0,6,0,8,0,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59935 : Forces 13 101 10 [1,4,0,6,0,8,0,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step112484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112485⟩, True.intro⟩, step112486⟩, True.intro⟩, step112487⟩, True.intro⟩, step112488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27940 : Forces 13 101 9 [1,4,0,6,0,8,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step59930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59931⟩, True.intro⟩, step59932⟩, True.intro⟩, step59933⟩, True.intro⟩, step59934⟩, True.intro⟩, step59935⟩, True.intro⟩
  decide +kernel

theorem step59936 : Forces 13 101 10 [1,4,0,6,0,0,8,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step59937 : Forces 13 101 10 [1,4,9,6,0,0,8,2,0,7,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step59938 : Forces 13 101 10 [1,4,0,6,9,0,8,2,0,7,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step59939 : Forces 13 101 10 [1,4,0,6,0,9,8,2,0,7,0,3] [] Required := by
  refine priced 4999 [(255,p 0x3262d464c4a05a4e29262241483c618830c2),(51,p 0x3262d464c4a05a4e29262241482c518828c2),(204,p 0x19316a2a525025271a294824418820c2),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step59940 : Forces 13 101 10 [1,4,0,6,0,0,8,2,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step180072 : Forces 13 101 12 [1,4,0,6,0,0,8,2,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180073 : Forces 13 101 12 [1,4,11,6,0,0,8,2,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180074 : Forces 13 101 12 [1,4,0,6,11,0,8,2,0,7,9,3] [] Required := by
  refine priced 9997 [(952,p 0x64c4a0524e44831441882c518828c2),(238,p 0x13252822318a24418820c2),(477,p 0x318c)] ?_
  decide +kernel

theorem step180075 : Forces 13 101 12 [1,4,0,6,0,11,8,2,0,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180076 : Forces 13 101 12 [1,4,0,6,0,0,8,2,11,7,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step112489 : Forces 13 101 11 [1,4,0,6,0,0,8,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step180072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180073⟩, True.intro⟩, step180074⟩, step180075⟩, True.intro⟩, True.intro⟩, step180076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59941 : Forces 13 101 10 [1,4,0,6,0,0,8,2,0,7,9,3] [] Required := by
  refine advance 6 8 ?_ step112489
  decide +kernel

theorem step27941 : Forces 13 101 9 [1,4,0,6,0,0,8,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step59936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59937⟩, True.intro⟩, step59938⟩, step59939⟩, True.intro⟩, True.intro⟩, step59940⟩, True.intro⟩, step59941⟩, True.intro⟩
  decide +kernel

theorem step27942 : Forces 13 101 9 [1,4,0,6,0,0,0,2,8,7,0,3] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step59942 : Forces 13 101 10 [1,4,0,6,0,0,0,2,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step59943 : Forces 13 101 10 [1,4,9,6,0,0,0,2,0,7,8,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step59944 : Forces 13 101 10 [1,4,0,6,9,0,0,2,0,7,8,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step112490 : Forces 13 101 11 [1,4,0,6,0,9,0,2,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112491 : Forces 13 101 11 [1,4,10,6,0,9,0,2,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step112492 : Forces 13 101 11 [1,4,0,6,10,9,0,2,0,7,8,3] [] Required := by
  refine priced 10005 [(312,p 0x64c4a0a92730839441c834618830c2),(313,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step357578 : Forces 13 101 14 [1,4,0,6,0,9,10,2,0,7,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357579 : Forces 13 101 14 [1,4,13,6,0,9,10,2,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357580 : Forces 13 101 14 [1,4,0,6,13,9,10,2,0,7,8,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step357581 : Forces 13 101 14 [1,4,0,6,0,9,10,2,13,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268031 : Forces 13 101 13 [1,4,0,6,0,9,10,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step357578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357579⟩, True.intro⟩, step357580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180077 : Forces 13 101 12 [1,4,0,6,0,9,10,2,0,7,8,3] [] Required := by
  refine advance 6 8 ?_ step268031
  decide +kernel

theorem step112493 : Forces 13 101 11 [1,4,0,6,0,9,10,2,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step180077
  decide +kernel

theorem step112494 : Forces 13 101 11 [1,4,0,6,0,9,0,2,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59945 : Forces 13 101 10 [1,4,0,6,0,9,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step112490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112491⟩, True.intro⟩, step112492⟩, True.intro⟩, step112493⟩, True.intro⟩, step112494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59946 : Forces 13 101 10 [1,4,0,6,0,0,9,2,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59947 : Forces 13 101 10 [1,4,0,6,0,0,0,2,9,7,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27943 : Forces 13 101 9 [1,4,0,6,0,0,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step59942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59943⟩, True.intro⟩, step59944⟩, step59945⟩, step59946⟩, True.intro⟩, step59947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12758 : Forces 13 101 8 [1,4,0,6,0,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step27937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27938⟩, True.intro⟩, step27939⟩, step27940⟩, step27941⟩, True.intro⟩, step27942⟩, True.intro⟩, step27943⟩, True.intro⟩
  decide +kernel

theorem step27944 : Forces 13 101 9 [1,4,0,6,0,0,0,2,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step27945 : Forces 13 101 9 [1,4,8,6,0,0,0,2,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step27946 : Forces 13 101 9 [1,4,0,6,8,0,0,2,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step59948 : Forces 13 101 10 [1,4,0,6,0,8,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step59949 : Forces 13 101 10 [1,4,9,6,0,8,0,2,0,0,7,3] [] Required := by
  refine priced 10002 [(426,p 0x1964c4a0992731118a40c51852882942),(212,p 0x6572d282641cc3462902946),(1277,p 0x3299294111ce61a2948),(851,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step59950 : Forces 13 101 10 [1,4,0,6,9,8,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step268032 : Forces 13 101 13 [1,4,0,6,0,8,9,2,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268033 : Forces 13 101 13 [1,4,12,6,0,8,9,2,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step268034 : Forces 13 101 13 [1,4,0,6,12,8,9,2,0,0,7,3] [] Required := by
  refine priced 10001 [(851,p 0x32c98940a49c4a4c34518828c2),(213,p 0x194c94a04a4e2c418820c2)] ?_
  decide +kernel

theorem step357582 : Forces 13 101 14 [1,4,0,6,0,8,9,2,12,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357583 : Forces 13 101 14 [1,4,13,6,0,8,9,2,12,0,7,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step357584 : Forces 13 101 14 [1,4,0,6,13,8,9,2,12,0,7,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step357585 : Forces 13 101 14 [1,4,0,6,0,8,9,2,12,13,7,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step268035 : Forces 13 101 13 [1,4,0,6,0,8,9,2,12,0,7,3] [] Required := by
  refine splitGap ?_ step357582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357583⟩, True.intro⟩, step357584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268036 : Forces 13 101 13 [1,4,0,6,0,8,9,2,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step180078 : Forces 13 101 12 [1,4,0,6,0,8,9,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step268032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268033⟩, True.intro⟩, step268034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268035⟩, step268036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112495 : Forces 13 101 11 [1,4,0,6,0,8,9,2,0,0,7,3] [] Required := by
  refine advance 6 8 ?_ step180078
  decide +kernel

theorem step59951 : Forces 13 101 10 [1,4,0,6,0,8,9,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112495
  decide +kernel

theorem step268037 : Forces 13 101 13 [1,4,0,6,0,8,0,2,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268038 : Forces 13 101 13 [1,4,12,6,0,8,0,2,9,0,7,3] [] Required := by
  refine priced 10002 [(227,p 0xc98a48c520a92731120a40c51862883142),(228,p 0xc98a48c520992731118a40c51852882942),(1136,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step268039 : Forces 13 101 13 [1,4,0,6,12,8,0,2,9,0,7,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step357586 : Forces 13 101 14 [1,4,0,6,0,8,12,2,9,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357587 : Forces 13 101 14 [1,4,13,6,0,8,12,2,9,0,7,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step357588 : Forces 13 101 14 [1,4,0,6,13,8,12,2,9,0,7,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357589 : Forces 13 101 14 [1,4,0,6,0,8,12,2,9,13,7,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step268040 : Forces 13 101 13 [1,4,0,6,0,8,12,2,9,0,7,3] [] Required := by
  refine splitGap ?_ step357586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357587⟩, True.intro⟩, step357588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268041 : Forces 13 101 13 [1,4,0,6,0,8,0,2,9,12,7,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step180079 : Forces 13 101 12 [1,4,0,6,0,8,0,2,9,0,7,3] [] Required := by
  refine splitGap ?_ step268037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268038⟩, True.intro⟩, step268039⟩, True.intro⟩, step268040⟩, True.intro⟩, True.intro⟩, step268041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112496 : Forces 13 101 11 [1,4,0,6,0,8,0,2,9,0,7,3] [] Required := by
  refine advance 7 9 ?_ step180079
  decide +kernel

theorem step59952 : Forces 13 101 10 [1,4,0,6,0,8,0,2,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112496
  decide +kernel

theorem step180080 : Forces 13 101 12 [1,4,0,6,0,8,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180081 : Forces 13 101 12 [1,4,11,6,0,8,0,2,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180082 : Forces 13 101 12 [1,4,0,6,11,8,0,2,0,9,7,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180083 : Forces 13 101 12 [1,4,0,6,0,8,11,2,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180084 : Forces 13 101 12 [1,4,0,6,0,8,0,2,11,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112497 : Forces 13 101 11 [1,4,0,6,0,8,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180081⟩, True.intro⟩, step180082⟩, True.intro⟩, step180083⟩, True.intro⟩, step180084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59953 : Forces 13 101 10 [1,4,0,6,0,8,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112497
  decide +kernel

theorem step27947 : Forces 13 101 9 [1,4,0,6,0,8,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step59948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59949⟩, True.intro⟩, step59950⟩, True.intro⟩, step59951⟩, True.intro⟩, step59952⟩, step59953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27948 : Forces 13 101 9 [1,4,0,6,0,0,8,2,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27949 : Forces 13 101 9 [1,4,0,6,0,0,0,2,8,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step59954 : Forces 13 101 10 [1,4,0,6,0,0,0,2,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step59955 : Forces 13 101 10 [1,4,9,6,0,0,0,2,0,8,7,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step59956 : Forces 13 101 10 [1,4,0,6,9,0,0,2,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step180085 : Forces 13 101 12 [1,4,0,6,0,9,0,2,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180086 : Forces 13 101 12 [1,4,11,6,0,9,0,2,0,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step268042 : Forces 13 101 13 [1,4,0,6,11,9,0,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268043 : Forces 13 101 13 [1,4,12,6,11,9,0,2,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step357590 : Forces 13 101 14 [1,4,0,6,11,9,12,2,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step357591 : Forces 13 101 14 [1,4,13,6,11,9,12,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step357592 : Forces 13 101 14 [1,4,0,6,11,9,12,2,13,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268044 : Forces 13 101 13 [1,4,0,6,11,9,12,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step357590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268045 : Forces 13 101 13 [1,4,0,6,11,9,0,2,12,8,7,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step180087 : Forces 13 101 12 [1,4,0,6,11,9,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268044⟩, True.intro⟩, step268045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268046 : Forces 13 101 13 [1,4,0,6,0,9,11,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268047 : Forces 13 101 13 [1,4,12,6,0,9,11,2,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step268048 : Forces 13 101 13 [1,4,0,6,12,9,11,2,0,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step268049 : Forces 13 101 13 [1,4,0,6,0,9,11,2,12,8,7,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step180088 : Forces 13 101 12 [1,4,0,6,0,9,11,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268047⟩, True.intro⟩, step268048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180089 : Forces 13 101 12 [1,4,0,6,0,9,0,2,11,8,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112498 : Forces 13 101 11 [1,4,0,6,0,9,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step180085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180086⟩, True.intro⟩, step180087⟩, True.intro⟩, step180088⟩, True.intro⟩, step180089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59957 : Forces 13 101 10 [1,4,0,6,0,9,0,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112498
  decide +kernel

theorem step268050 : Forces 13 101 13 [1,4,0,6,0,0,9,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268051 : Forces 13 101 13 [1,4,12,6,0,0,9,2,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step268052 : Forces 13 101 13 [1,4,0,6,12,0,9,2,0,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step357593 : Forces 13 101 14 [1,4,0,6,0,12,9,2,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357594 : Forces 13 101 14 [1,4,13,6,0,12,9,2,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step408158 : Forces 13 101 15 [1,4,0,6,13,12,9,2,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408159 : Forces 13 101 15 [1,4,14,6,13,12,9,2,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408160 : Forces 13 101 15 [1,4,0,6,13,12,9,2,14,8,7,3] [] Required := by
  refine collision 4 7 7 12 34 ?_
  decide +kernel

theorem step357595 : Forces 13 101 14 [1,4,0,6,13,12,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step408158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357596 : Forces 13 101 14 [1,4,0,6,0,12,9,2,13,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268053 : Forces 13 101 13 [1,4,0,6,0,12,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step357593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357594⟩, True.intro⟩, step357595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268054 : Forces 13 101 13 [1,4,0,6,0,0,9,2,12,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step180090 : Forces 13 101 12 [1,4,0,6,0,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268051⟩, True.intro⟩, step268052⟩, step268053⟩, True.intro⟩, True.intro⟩, step268054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112499 : Forces 13 101 11 [1,4,0,6,0,0,9,2,0,8,7,3] [] Required := by
  refine advance 6 8 ?_ step180090
  decide +kernel

theorem step59958 : Forces 13 101 10 [1,4,0,6,0,0,9,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112499
  decide +kernel

theorem step59959 : Forces 13 101 10 [1,4,0,6,0,0,0,2,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step27950 : Forces 13 101 9 [1,4,0,6,0,0,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step59954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59955⟩, True.intro⟩, step59956⟩, step59957⟩, step59958⟩, True.intro⟩, step59959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12759 : Forces 13 101 8 [1,4,0,6,0,0,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step27944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27945⟩, True.intro⟩, step27946⟩, step27947⟩, step27948⟩, True.intro⟩, step27949⟩, step27950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5852 : Forces 13 101 7 [1,4,0,6,0,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step12752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12753⟩, True.intro⟩, step12754⟩, step12755⟩, step12756⟩, True.intro⟩, step12757⟩, step12758⟩, step12759⟩, True.intro⟩
  decide +kernel

theorem step12760 : Forces 13 101 8 [1,4,0,0,6,0,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
