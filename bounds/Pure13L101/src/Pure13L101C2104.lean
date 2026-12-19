import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21066 : Forces 13 101 8 [3,0,0,1,0,0,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step48184 : Forces 13 101 9 [3,7,0,1,0,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step48185 : Forces 13 101 9 [3,7,8,1,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step48186 : Forces 13 101 9 [3,7,0,1,8,0,0,5,0,0,4,2] [] Required := by
  refine priced 73 [(5,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941544831431882c518828c2),(1,p 0x32c96941344731431882c518828c2),(4,p 0xa52839ce)] ?_
  decide +kernel

theorem step98526 : Forces 13 101 10 [3,7,0,1,0,8,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98527 : Forces 13 101 10 [3,7,9,1,0,8,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98528 : Forces 13 101 10 [3,7,0,1,9,8,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251735 : Forces 13 101 12 [3,7,0,1,0,8,9,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251736 : Forces 13 101 12 [3,7,11,1,0,8,9,5,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step251737 : Forces 13 101 12 [3,7,0,1,11,8,9,5,0,0,4,2] [] Required := by
  refine priced 9999 [(357,p 0x32c98940c49c4a4c34618828c2),(357,p 0x32c98940a49c4a4c34618828c2),(715,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step251738 : Forces 13 101 12 [3,7,0,1,0,8,9,5,11,0,4,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step251739 : Forces 13 101 12 [3,7,0,1,0,8,9,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164581 : Forces 13 101 11 [3,7,0,1,0,8,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step251735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251736⟩, True.intro⟩, step251737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251738⟩, step251739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98529 : Forces 13 101 10 [3,7,0,1,0,8,9,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step164581
  decide +kernel

theorem step98530 : Forces 13 101 10 [3,7,0,1,0,8,0,5,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394834518820c2),(1,p 0x19314914a41324e61e39482c418820c2)] ?_
  decide +kernel

theorem step251740 : Forces 13 101 12 [3,7,0,1,0,8,0,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251741 : Forces 13 101 12 [3,7,11,1,0,8,0,5,0,9,4,2] [] Required := by
  refine priced 10000 [(217,p 0x64c4a0990730f18a40c51862882942),(870,p 0xc92941320e61e3148),(217,p 0xc92941120e61a3148),(870,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step251742 : Forces 13 101 12 [3,7,0,1,11,8,0,5,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step348123 : Forces 13 101 13 [3,7,0,1,0,8,11,5,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348124 : Forces 13 101 13 [3,7,12,1,0,8,11,5,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348125 : Forces 13 101 13 [3,7,0,1,12,8,11,5,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348126 : Forces 13 101 13 [3,7,0,1,0,8,11,5,12,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step251743 : Forces 13 101 12 [3,7,0,1,0,8,11,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step348123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348124⟩, True.intro⟩, step348125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251744 : Forces 13 101 12 [3,7,0,1,0,8,0,5,11,9,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164582 : Forces 13 101 11 [3,7,0,1,0,8,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step251740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251741⟩, True.intro⟩, step251742⟩, True.intro⟩, step251743⟩, True.intro⟩, step251744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98531 : Forces 13 101 10 [3,7,0,1,0,8,0,5,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step164582
  decide +kernel

theorem step48187 : Forces 13 101 9 [3,7,0,1,0,8,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step98526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98527⟩, True.intro⟩, step98528⟩, True.intro⟩, step98529⟩, True.intro⟩, step98530⟩, step98531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98532 : Forces 13 101 10 [3,7,0,1,0,0,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step98533 : Forces 13 101 10 [3,7,9,1,0,0,8,5,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98534 : Forces 13 101 10 [3,7,0,1,9,0,8,5,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251745 : Forces 13 101 12 [3,7,0,1,0,9,8,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251746 : Forces 13 101 12 [3,7,11,1,0,9,8,5,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step251747 : Forces 13 101 12 [3,7,0,1,11,9,8,5,0,0,4,2] [] Required := by
  refine priced 9999 [(357,p 0x32c98940c49c4a4c34618828c2),(357,p 0x32c98940a49c4a4c34618828c2),(715,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step251748 : Forces 13 101 12 [3,7,0,1,0,9,8,5,11,0,4,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step251749 : Forces 13 101 12 [3,7,0,1,0,9,8,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164583 : Forces 13 101 11 [3,7,0,1,0,9,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step251745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251746⟩, True.intro⟩, step251747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251748⟩, step251749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98535 : Forces 13 101 10 [3,7,0,1,0,9,8,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step164583
  decide +kernel

theorem step98536 : Forces 13 101 10 [3,7,0,1,0,0,8,5,9,0,4,2] [] Required := by
  refine priced 10001 [(471,p 0x19314918a40b51c9a2414834518828c2),(117,p 0xc98a48b52089e39482c518820c2),(118,p 0x64c52489e39482c418820c2),(235,p 0x64c52489e314824418820c2),(353,p 0x64b52489a314824418820c2)] ?_
  decide +kernel

theorem step98537 : Forces 13 101 10 [3,7,0,1,0,0,8,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48188 : Forces 13 101 9 [3,7,0,1,0,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step98532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98533⟩, True.intro⟩, step98534⟩, step98535⟩, True.intro⟩, True.intro⟩, step98536⟩, step98537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48189 : Forces 13 101 9 [3,7,0,1,0,0,0,5,8,0,4,2] [] Required := by
  refine priced 10002 [(27,p 0x32629231482a9a2394834618830c2),(826,p 0x3262923148269a239482c518828c2),(320,p 0x32629229482699a314824418820c2),(54,p 0x294a22796294824418820c2),(213,p 0x1e318c)] ?_
  decide +kernel

theorem step98538 : Forces 13 101 10 [3,7,0,1,0,0,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98539 : Forces 13 101 10 [3,7,9,1,0,0,0,5,0,8,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98540 : Forces 13 101 10 [3,7,0,1,9,0,0,5,0,8,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251750 : Forces 13 101 12 [3,7,0,1,0,9,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251751 : Forces 13 101 12 [3,7,11,1,0,9,0,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step251752 : Forces 13 101 12 [3,7,0,1,11,9,0,5,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403286 : Forces 13 101 14 [3,7,0,1,0,9,11,5,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403287 : Forces 13 101 14 [3,7,13,1,0,9,11,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step403288 : Forces 13 101 14 [3,7,0,1,13,9,11,5,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step403289 : Forces 13 101 14 [3,7,0,1,0,9,11,5,13,8,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step348127 : Forces 13 101 13 [3,7,0,1,0,9,11,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step403286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403287⟩, True.intro⟩, step403288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251753 : Forces 13 101 12 [3,7,0,1,0,9,11,5,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step348127
  decide +kernel

theorem step251754 : Forces 13 101 12 [3,7,0,1,0,9,0,5,11,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164584 : Forces 13 101 11 [3,7,0,1,0,9,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step251750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251751⟩, True.intro⟩, step251752⟩, True.intro⟩, step251753⟩, True.intro⟩, step251754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98541 : Forces 13 101 10 [3,7,0,1,0,9,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step164584
  decide +kernel

theorem step98542 : Forces 13 101 10 [3,7,0,1,0,0,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step98543 : Forces 13 101 10 [3,7,0,1,0,0,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step48190 : Forces 13 101 9 [3,7,0,1,0,0,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step98538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98539⟩, True.intro⟩, step98540⟩, step98541⟩, step98542⟩, True.intro⟩, step98543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21067 : Forces 13 101 8 [3,7,0,1,0,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48185⟩, True.intro⟩, step48186⟩, step48187⟩, step48188⟩, True.intro⟩, step48189⟩, step48190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21068 : Forces 13 101 8 [3,0,7,1,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10004 [(198,p 0x659312832ba2414820a31a3082),(39,p 0x65931282e99e39481ca3162882),(237,p 0x6592d282a89e314818a3162882),(40,p 0x6592d282689e314818a3122082),(277,p 0x65925282689e314814a3122082),(39,p 0x65925282689a314814a3122082),(296,p 0x65525282289a294814a3122082),(317,p 0x32a92941144d14a4122082)] ?_
  decide +kernel

theorem step21069 : Forces 13 101 8 [3,0,0,1,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0x65931282699062883106962882),(541,p 0x65931282699062873105962882),(270,p 0x65929282689062873105962882)] ?_
  decide +kernel

theorem step48191 : Forces 13 101 9 [3,0,0,1,0,7,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step98544 : Forces 13 101 10 [3,8,0,1,0,7,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98545 : Forces 13 101 10 [3,8,9,1,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step98546 : Forces 13 101 10 [3,8,0,1,9,7,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(789,p 0x1964c4a0992730839441c834618828c2),(264,p 0x196494a0890730739439c824418818c2),(263,p 0x1925291e39cc)] ?_
  decide +kernel

theorem step98547 : Forces 13 101 10 [3,8,0,1,0,7,9,5,0,0,4,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c4a0624e292622414834518828c2),(208,p 0x1964c4a0524e252622414834518828c2),(625,p 0x65525281a314824418820c2)] ?_
  decide +kernel

theorem step98548 : Forces 13 101 10 [3,8,0,1,0,7,0,5,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394834518820c2),(1,p 0x19314914a41324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164585 : Forces 13 101 11 [3,8,0,1,0,7,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164586 : Forces 13 101 11 [3,8,10,1,0,7,0,5,0,9,4,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step164587 : Forces 13 101 11 [3,8,0,1,10,7,0,5,0,9,4,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step164588 : Forces 13 101 11 [3,8,0,1,0,7,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step164589 : Forces 13 101 11 [3,8,0,1,0,7,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step98549 : Forces 13 101 10 [3,8,0,1,0,7,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step164585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164586⟩, True.intro⟩, step164587⟩, True.intro⟩, step164588⟩, True.intro⟩, step164589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48192 : Forces 13 101 9 [3,8,0,1,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step98544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98545⟩, True.intro⟩, step98546⟩, True.intro⟩, step98547⟩, True.intro⟩, step98548⟩, step98549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48193 : Forces 13 101 9 [3,0,8,1,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x32c98941524e61e394818a3122082),(1111,p 0x32a92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step48194 : Forces 13 101 9 [3,0,0,1,8,7,0,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step48195 : Forces 13 101 9 [3,0,0,1,0,7,8,5,0,0,4,2] [] Required := by
  refine priced 10002 [(612,p 0x32c98940a49c4a4c4482906922082),(204,p 0x32c98940949c4a4c3c72905922082),(613,p 0xca64a503462904922082),(204,p 0xa5281084)] ?_
  decide +kernel

theorem step48196 : Forces 13 101 9 [3,0,0,1,0,7,0,5,8,0,4,2] [] Required := by
  refine priced 17 [(1,p 0x32629231482a49cc4482906962882),(1,p 0x32629229482649cc3462905922082)] ?_
  decide +kernel

theorem step48197 : Forces 13 101 9 [3,0,0,1,0,7,0,5,0,8,4,2] [] Required := by
  refine priced 10001 [(667,p 0x1931282a49cc4482906962082),(222,p 0x1929282241cc3462904922082),(444,p 0x1525282241cc3462904922082)] ?_
  decide +kernel

theorem step21070 : Forces 13 101 8 [3,0,0,1,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48192⟩, step48193⟩, True.intro⟩, step48194⟩, True.intro⟩, step48195⟩, True.intro⟩, step48196⟩, step48197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21071 : Forces 13 101 8 [3,0,0,1,0,0,7,5,0,0,4,2] [] Required := by
  refine priced 10003 [(725,p 0x65931281893934482907962882),(289,p 0x3299294112c52904922082),(145,p 0x18a50731848a1082),(145,p 0x63181084)] ?_
  decide +kernel

theorem step21072 : Forces 13 101 8 [3,0,0,1,0,0,0,5,7,0,4,2] [] Required := by
  refine priced 10002 [(66,p 0x64c52462906574c929089a3082),(263,p 0x64c524629065344829079a2882),(460,p 0x64c52462904d33c72906962082),(198,p 0x64c52462904d13462905922082),(197,p 0x44631848a1082)] ?_
  decide +kernel

theorem step21073 : Forces 13 101 8 [3,0,0,1,0,0,0,5,0,7,4,2] [] Required := by
  refine priced 10000 [(444,p 0x3262505534482906962882),(223,p 0x3262504d13c72905922082),(444,p 0x3252504513462905922082),(111,p 0x4a5244f2c529048a1082),(334,p 0x4a5244d2c529048a1082),(777,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step9603 : Forces 13 101 7 [3,0,0,1,0,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step21066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21067⟩, step21068⟩, True.intro⟩, step21069⟩, step21070⟩, step21071⟩, True.intro⟩, step21072⟩, step21073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3733 : Forces 13 101 6 [3,0,0,1,0,0,0,5,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9603
  decide +kernel

theorem step3734 : Forces 13 101 6 [3,0,0,1,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98a4974d33c72905962882),(1,p 0xc98a4974d33c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step3735 : Forces 13 101 6 [3,0,0,1,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10000 [(185,p 0x6595513c72906962882),(185,p 0x6594d13c72906962082),(186,p 0x6594d13c72905962082),(555,p 0x6574d13c72905922082),(185,p 0x4d144f2c529048a1082),(185,p 0x4d13cf2c529048a1082),(186,p 0x113cf2c529048a1082),(740,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step1222 : Forces 13 101 5 [0,3,0,1,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d344729058a310b),(1,p 0x6596534d13c62904883109),(1,p 0x6594d344f3452903863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3736 : Forces 13 101 6 [4,3,0,1,0,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step3737 : Forces 13 101 6 [4,3,5,1,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step3738 : Forces 13 101 6 [4,3,0,1,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(297,p 0x196596534c8314418834518828c2),(446,p 0x196596534c831439882c518828c2),(298,p 0x1965955344831439882c518828c2),(37,p 0x196595533c731439882c518828c2),(112,p 0x65929291e318c)] ?_
  decide +kernel

theorem step3739 : Forces 13 101 6 [4,3,0,1,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(345,p 0x1965965524e622414834618828c2),(689,p 0x1965955320e61e394824418820c2),(115,p 0x1965955120e61a314824418820c2),(230,p 0x196554d120e61a314824418820c2),(230,p 0xc5ac4210)] ?_
  decide +kernel

theorem step3740 : Forces 13 101 6 [4,3,0,1,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(182,p 0x1965964a41c9a2414834518828c2),(1091,p 0x1965954941c89e39482c418820c2),(91,p 0x196554c941c896294824418820c2),(91,p 0xc94a508420318c),(90,p 0x64a5284210),(637,p 0xc5ac4210)] ?_
  decide +kernel

theorem step3741 : Forces 13 101 6 [4,3,0,1,0,0,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x1965931282a9a2414834518828c2),(312,p 0x1965729282689a314824418820c2),(157,p 0x1965729282289a314824418820c2),(156,p 0x1965525282289a314824418820c2),(313,p 0x64a52839ce),(1406,p 0x5ad6)] ?_
  decide +kernel

theorem step3742 : Forces 13 101 6 [4,3,0,1,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 9997 [(196,p 0x1964c524caa99e394834518828c2),(392,p 0x1964c524ca699e394834518828c2),(196,p 0x1964c524ca699e39482c418820c2),(392,p 0x1964c524aa699e39482c418820c2),(393,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step3743 : Forces 13 101 6 [4,3,0,1,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(208,p 0x19316a32caa9a2414834518828c2),(209,p 0x19316a32caa89e39482c518820c2),(625,p 0x19316a32aa689e39482c518820c2),(208,p 0x19316a32aa289a314824418820c2),(833,p 0xc5ac89e318c)] ?_
  decide +kernel

theorem step3744 : Forces 13 101 6 [4,3,0,1,0,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step1223 : Forces 13 101 5 [4,3,0,1,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3737⟩, True.intro⟩, step3738⟩, step3739⟩, step3740⟩, step3741⟩, step3742⟩, step3743⟩, step3744⟩, True.intro⟩
  decide +kernel

theorem step1224 : Forces 13 101 5 [0,3,4,1,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a2394814a30a510b),(1,p 0xcb2ca69a278c5209),(1,p 0xcb29a689e68a5207),(6,p 0x3)] ?_
  decide +kernel

theorem step1225 : Forces 13 101 5 [0,3,0,1,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(906,p 0x32cb2ca6990628731058a310b),(30,p 0x32cb29a2890628731058a310b),(146,p 0x32cae8a2890628731058a310b),(29,p 0x32cae8a278e628731058a310b),(263,p 0x196494a478c6305)] ?_
  decide +kernel

theorem step1226 : Forces 13 101 5 [0,3,0,1,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(161,p 0x32cb2caa51cc44829068c310d),(323,p 0x32cb2caa51cc44829068c3109),(161,p 0x32cb2aa641cc3c72904883109),(161,p 0x32cb29a641cc3c62904883109),(162,p 0x32cb29a241cc3c62904883109),(161,p 0x32cb29a241cc3462904883109),(161,p 0x32caa9a241cc3462904883109),(807,p 0x18b583)] ?_
  decide +kernel

theorem step1227 : Forces 13 101 5 [0,3,0,1,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 10000 [(345,p 0x32cb2c96839344829058a310b),(345,p 0x32cb2a9283913c729058a3109),(689,p 0x32cae99283913c62904883109),(345,p 0xc94a505),(690,p 0x16b585)] ?_
  decide +kernel

theorem step1228 : Forces 13 101 5 [0,3,0,1,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(667,p 0x32cb2625055344829058a310b),(666,p 0x32caa52504513462904883109),(1000,p 0x18b585)] ?_
  decide +kernel

theorem step1229 : Forces 13 101 5 [0,3,0,1,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a4994d344729058a310b),(666,p 0x32c98a4934d13c62904883109),(4000,p 0x3)] ?_
  decide +kernel

theorem step1230 : Forces 13 101 5 [0,3,0,1,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(195,p 0x3262d465965544829068c310b),(124,p 0x3262d465955144829058a310b),(603,p 0x3262d46554d13c729058a3109),(284,p 0x3262d46554513462904883109),(35,p 0x3262d45534513462904883109),(532,p 0x192d6a2278c6305)] ?_
  decide +kernel

theorem step1231 : Forces 13 101 5 [0,3,0,1,0,0,0,0,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x196574d13c729058a3109),(1,p 0x2278c6305)] ?_
  decide +kernel

theorem step293 : Forces 13 101 4 [0,3,0,1,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step1222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1223⟩, True.intro⟩, step1224⟩, True.intro⟩, step1225⟩, step1226⟩, step1227⟩, step1228⟩, step1229⟩, step1230⟩, step1231⟩, True.intro⟩
  decide +kernel

theorem step294 : Forces 13 101 4 [0,0,3,1,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6596594d344729029462cb),(1,p 0x32cb29a689e3148249),(1,p 0x32ca69a279a29481c7),(6,p 0x3)] ?_
  decide +kernel

theorem step295 : Forces 13 101 4 [0,0,0,1,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 100 [(1,p 0x6596594d320c510620f3cb),(8,p 0x6596594d320c50e620b2cb),(1,p 0x6596534d120c50e620b2cb),(1,p 0x6596514511cc50c6209249),(46,p 0x3)] ?_
  decide +kernel

theorem step296 : Forces 13 101 4 [0,0,0,1,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(435,p 0x659659549398890520d34b),(869,p 0x6596534c839878c5209249),(435,p 0x64a5284210145)] ?_
  decide +kernel

theorem step297 : Forces 13 101 4 [0,0,0,1,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 9998 [(333,p 0x659659310726890520d2cb),(667,p 0x65965525072278e520b249),(333,p 0x65955321072268c5209249),(1334,p 0x5ad6143)] ?_
  decide +kernel

theorem step298 : Forces 13 101 4 [0,0,0,1,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(623,p 0x65964c4a0ba6890520d2cb),(32,p 0x65964c4a09a268c520d2c9),(64,p 0x65964c4a09a268c5209249),(32,p 0x65964b4a08a268c5209249),(479,p 0x6595494a08a268c5209249),(16,p 0x19314a0c6309145),(64,p 0x64a528318c145)] ?_
  decide +kernel

theorem step299 : Forces 13 101 4 [0,0,0,1,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x6593149329a688e520b2cb),(666,p 0x6593149269a278c5209249),(4000,p 0x3)] ?_
  decide +kernel

theorem step300 : Forces 13 101 4 [0,0,0,1,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(51,p 0x64c5a8cb2ba6890520d34b),(434,p 0x64c5a8cb2aa2890520b2cb),(51,p 0x64c5a8cb29a278e520b249),(127,p 0x64c5a8caa9a278e520b249),(51,p 0x64c5a8caa9a278c5209249),(230,p 0x64c5a8ca69a278c5209249),(178,p 0x64c5a8ca68a278c5209249),(51,p 0x64c5a8ca68a268c5209249),(205,p 0x64c5a8ba68a268c5209249),(204,p 0x64c5a889e318c145),(306,p 0x143)] ?_
  decide +kernel

end Pure13L101
