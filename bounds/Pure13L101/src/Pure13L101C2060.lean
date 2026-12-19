import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20777 : Forces 13 101 8 [4,1,0,0,0,6,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20778 : Forces 13 101 8 [4,1,7,0,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0xcb2c98941524e62268c41862083102),(217,p 0xcb2a94941120e61e58841842082102),(435,p 0xcb2a94941120e61a58841842082102),(217,p 0xcb2a92941120e61a58841842082102),(435,p 0xcaa99294111ce61a2108),(1087,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step47617 : Forces 13 101 9 [4,1,0,7,0,6,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47618 : Forces 13 101 9 [4,1,8,7,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step47619 : Forces 13 101 9 [4,1,0,7,8,6,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step47620 : Forces 13 101 9 [4,1,0,7,0,6,8,3,0,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0x65964c4a0524e292622414834618828c2),(588,p 0x32caa525025271a314824418820c2),(589,p 0x325294)] ?_
  decide +kernel

theorem step47621 : Forces 13 101 9 [4,1,0,7,0,6,0,3,8,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0x659314918a41524e622394834618830c2),(667,p 0x659314918a41524e62239482c518828c2),(400,p 0x659294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step47622 : Forces 13 101 9 [4,1,0,7,0,6,0,3,0,8,0,2] [] Required := by
  refine priced 51 [(2,p 0x64c5a8c98941928e622414834618828c2),(1,p 0x64c5a8c98941524e622414834618828c2),(3,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step97567 : Forces 13 101 10 [4,1,0,7,0,6,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97568 : Forces 13 101 10 [4,1,9,7,0,6,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97569 : Forces 13 101 10 [4,1,0,7,9,6,0,3,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834618828c2),(1,p 0x1964c4a0990730839439c82c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step97570 : Forces 13 101 10 [4,1,0,7,0,6,9,3,0,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0x1964c4a05a4e292622414834618828c2),(294,p 0x1964c4a0524e252622414834618828c2),(588,p 0xcaa525025271a314824418820c2),(589,p 0x5294)] ?_
  decide +kernel

theorem step97571 : Forces 13 101 10 [4,1,0,7,0,6,0,3,9,0,8,2] [] Required := by
  refine priced 102 [(3,p 0x19314918a41528e622414834618830c2),(2,p 0x19314918a41524e622394834618830c2),(6,p 0x19314914a41324e61e314824418820c2),(1,p 0x19314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step250427 : Forces 13 101 12 [4,1,0,7,0,6,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250428 : Forces 13 101 12 [4,1,11,7,0,6,0,3,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step250429 : Forces 13 101 12 [4,1,0,7,11,6,0,3,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step250430 : Forces 13 101 12 [4,1,0,7,0,6,11,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step250431 : Forces 13 101 12 [4,1,0,7,0,6,0,3,11,9,8,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163488 : Forces 13 101 11 [4,1,0,7,0,6,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step250427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250428⟩, True.intro⟩, step250429⟩, True.intro⟩, step250430⟩, True.intro⟩, step250431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97572 : Forces 13 101 10 [4,1,0,7,0,6,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step163488
  decide +kernel

theorem step47623 : Forces 13 101 9 [4,1,0,7,0,6,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step97567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97568⟩, True.intro⟩, step97569⟩, True.intro⟩, step97570⟩, True.intro⟩, step97571⟩, step97572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20779 : Forces 13 101 8 [4,1,0,7,0,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step47617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47618⟩, True.intro⟩, step47619⟩, True.intro⟩, step47620⟩, True.intro⟩, step47621⟩, step47622⟩, step47623⟩, True.intro⟩
  decide +kernel

theorem step47624 : Forces 13 101 9 [4,1,0,0,7,6,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step47625 : Forces 13 101 9 [4,1,8,0,7,6,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step47626 : Forces 13 101 9 [4,1,0,8,7,6,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step47627 : Forces 13 101 9 [4,1,0,0,7,6,8,3,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step47628 : Forces 13 101 9 [4,1,0,0,7,6,0,3,8,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step97573 : Forces 13 101 10 [4,1,0,0,7,6,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97574 : Forces 13 101 10 [4,1,9,0,7,6,0,3,0,8,0,2] [] Required := by
  refine priced 9998 [(735,p 0x3262d464c4a0a92730839478c41862083102),(294,p 0xc5ac4a524473982108),(147,p 0x316b12948739c2108),(1471,p 0x18b5894a439ce),(147,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step97575 : Forces 13 101 10 [4,1,0,9,7,6,0,3,0,8,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97576 : Forces 13 101 10 [4,1,0,0,7,6,9,3,0,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97577 : Forces 13 101 10 [4,1,0,0,7,6,0,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step163489 : Forces 13 101 11 [4,1,0,0,7,6,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163490 : Forces 13 101 11 [4,1,10,0,7,6,0,3,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163491 : Forces 13 101 11 [4,1,0,10,7,6,0,3,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163492 : Forces 13 101 11 [4,1,0,0,7,6,10,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step163493 : Forces 13 101 11 [4,1,0,0,7,6,0,3,10,8,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step97578 : Forces 13 101 10 [4,1,0,0,7,6,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step163489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163490⟩, step163491⟩, True.intro⟩, True.intro⟩, step163492⟩, True.intro⟩, step163493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47629 : Forces 13 101 9 [4,1,0,0,7,6,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step97573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97574⟩, step97575⟩, True.intro⟩, True.intro⟩, step97576⟩, True.intro⟩, step97577⟩, True.intro⟩, step97578⟩, True.intro⟩
  decide +kernel

theorem step97579 : Forces 13 101 10 [4,1,0,0,7,6,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97580 : Forces 13 101 10 [4,1,9,0,7,6,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97581 : Forces 13 101 10 [4,1,0,9,7,6,0,3,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834618828c2),(1,p 0x1964c4a0990730839439c82c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step97582 : Forces 13 101 10 [4,1,0,0,7,6,9,3,0,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0524e252612928f34618830c2),(953,p 0x32a92940d1c318818c2),(476,p 0x32992940b1c318818c2),(476,p 0x4a52)] ?_
  decide +kernel

theorem step97583 : Forces 13 101 10 [4,1,0,0,7,6,0,3,9,0,8,2] [] Required := by
  refine priced 10003 [(287,p 0x19314918a41524e612728f34618830c2),(681,p 0x19314918a41524e612728d2c518828c2),(36,p 0x1729490e73891c318818c2),(71,p 0xb94a4891c318818c2),(36,p 0x91c318818c2)] ?_
  decide +kernel

theorem step250432 : Forces 13 101 12 [4,1,0,0,7,6,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step431656 : Forces 13 101 15 [4,1,11,0,7,6,0,3,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step431657 : Forces 13 101 15 [4,1,11,14,7,6,0,3,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step431658 : Forces 13 101 15 [4,1,11,0,7,6,14,3,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step431659 : Forces 13 101 15 [4,1,11,0,7,6,0,3,14,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step402997 : Forces 13 101 14 [4,1,11,0,7,6,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step431656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431657⟩, True.intro⟩, True.intro⟩, step431658⟩, True.intro⟩, step431659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347340 : Forces 13 101 13 [4,1,11,0,7,6,0,3,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step402997
  decide +kernel

theorem step250433 : Forces 13 101 12 [4,1,11,0,7,6,0,3,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step347340
  decide +kernel

theorem step250434 : Forces 13 101 12 [4,1,0,11,7,6,0,3,0,9,8,2] [] Required := by
  refine priced 9999 [(533,p 0x64c4a0a94730939441c834618830c2),(267,p 0x64c4a0992730839439c834618830c2),(133,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step250435 : Forces 13 101 12 [4,1,0,0,7,6,11,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step250436 : Forces 13 101 12 [4,1,0,0,7,6,0,3,11,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1524e610728d2c518820c2),(1,p 0x1320e610728d2c518820c2)] ?_
  decide +kernel

theorem step163494 : Forces 13 101 11 [4,1,0,0,7,6,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step250432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250433⟩, step250434⟩, True.intro⟩, True.intro⟩, step250435⟩, True.intro⟩, step250436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97584 : Forces 13 101 10 [4,1,0,0,7,6,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step163494
  decide +kernel

theorem step47630 : Forces 13 101 9 [4,1,0,0,7,6,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step97579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97580⟩, step97581⟩, True.intro⟩, True.intro⟩, step97582⟩, True.intro⟩, step97583⟩, step97584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20780 : Forces 13 101 8 [4,1,0,0,7,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step47624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47625⟩, step47626⟩, True.intro⟩, True.intro⟩, step47627⟩, True.intro⟩, step47628⟩, step47629⟩, step47630⟩, True.intro⟩
  decide +kernel

theorem step20781 : Forces 13 101 8 [4,1,0,0,0,6,7,3,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20782 : Forces 13 101 8 [4,1,0,0,0,6,0,3,7,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step47631 : Forces 13 101 9 [4,1,0,0,0,6,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47632 : Forces 13 101 9 [4,1,8,0,0,6,0,3,0,7,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step47633 : Forces 13 101 9 [4,1,0,8,0,6,0,3,0,7,0,2] [] Required := by
  refine priced 34 [(1,p 0x64c5a8c98941928e622414834618828c2),(1,p 0x64c5a8c98941528e622414834618828c2),(2,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step97585 : Forces 13 101 10 [4,1,0,0,8,6,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97586 : Forces 13 101 10 [4,1,9,0,8,6,0,3,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step97587 : Forces 13 101 10 [4,1,0,9,8,6,0,3,0,7,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97588 : Forces 13 101 10 [4,1,0,0,8,6,9,3,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97589 : Forces 13 101 10 [4,1,0,0,8,6,0,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step163495 : Forces 13 101 11 [4,1,0,0,8,6,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163496 : Forces 13 101 11 [4,1,10,0,8,6,0,3,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163497 : Forces 13 101 11 [4,1,0,10,8,6,0,3,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step163498 : Forces 13 101 11 [4,1,0,0,8,6,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step163499 : Forces 13 101 11 [4,1,0,0,8,6,0,3,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step97590 : Forces 13 101 10 [4,1,0,0,8,6,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step163495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163496⟩, step163497⟩, True.intro⟩, True.intro⟩, step163498⟩, True.intro⟩, step163499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47634 : Forces 13 101 9 [4,1,0,0,8,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step97585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97586⟩, step97587⟩, True.intro⟩, True.intro⟩, step97588⟩, True.intro⟩, step97589⟩, True.intro⟩, step97590⟩, True.intro⟩
  decide +kernel

theorem step47635 : Forces 13 101 9 [4,1,0,0,0,6,8,3,0,7,0,2] [] Required := by
  refine priced 10004 [(537,p 0x64c5a8c98940c49c524c45134618828c2),(48,p 0x3262d454a4a04a4e34b24418820c2),(293,p 0x19316a2a4a5034b24418820c2),(634,p 0x19316a264a5034b1c318818c2),(49,p 0x19316a264a503491c318818c2)] ?_
  decide +kernel

theorem step47636 : Forces 13 101 9 [4,1,0,0,0,6,0,3,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97591 : Forces 13 101 10 [4,1,0,0,0,6,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97592 : Forces 13 101 10 [4,1,9,0,0,6,0,3,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step250437 : Forces 13 101 12 [4,1,0,9,0,6,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250438 : Forces 13 101 12 [4,1,11,9,0,6,0,3,0,7,8,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step250439 : Forces 13 101 12 [4,1,0,9,11,6,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250440 : Forces 13 101 12 [4,1,0,9,0,6,11,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step250441 : Forces 13 101 12 [4,1,0,9,0,6,0,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163500 : Forces 13 101 11 [4,1,0,9,0,6,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step250437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250438⟩, True.intro⟩, step250439⟩, True.intro⟩, step250440⟩, True.intro⟩, step250441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97593 : Forces 13 101 10 [4,1,0,9,0,6,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163500
  decide +kernel

theorem step97594 : Forces 13 101 10 [4,1,0,0,9,6,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step97595 : Forces 13 101 10 [4,1,0,0,0,6,9,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step97596 : Forces 13 101 10 [4,1,0,0,0,6,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47637 : Forces 13 101 9 [4,1,0,0,0,6,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step97591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97592⟩, step97593⟩, step97594⟩, True.intro⟩, step97595⟩, True.intro⟩, step97596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20783 : Forces 13 101 8 [4,1,0,0,0,6,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step47631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47632⟩, step47633⟩, step47634⟩, True.intro⟩, step47635⟩, True.intro⟩, step47636⟩, True.intro⟩, step47637⟩, True.intro⟩
  decide +kernel

theorem step47638 : Forces 13 101 9 [4,1,0,0,0,6,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47639 : Forces 13 101 9 [4,1,8,0,0,6,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step163501 : Forces 13 101 11 [4,1,0,8,0,6,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163502 : Forces 13 101 11 [4,1,10,8,0,6,0,3,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163503 : Forces 13 101 11 [4,1,0,8,10,6,0,3,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step250442 : Forces 13 101 12 [4,1,0,8,0,6,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250443 : Forces 13 101 12 [4,1,11,8,0,6,10,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step250444 : Forces 13 101 12 [4,1,0,8,11,6,10,3,0,0,7,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step250445 : Forces 13 101 12 [4,1,0,8,0,6,10,3,11,0,7,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c520528e294626414834618830c2),(778,p 0x32629229481e314824418820c2),(222,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step347341 : Forces 13 101 13 [4,1,0,8,0,6,10,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347342 : Forces 13 101 13 [4,1,12,8,0,6,10,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step347343 : Forces 13 101 13 [4,1,0,8,12,6,10,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step347344 : Forces 13 101 13 [4,1,0,8,0,6,10,3,12,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250446 : Forces 13 101 12 [4,1,0,8,0,6,10,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step347341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347342⟩, True.intro⟩, step347343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163504 : Forces 13 101 11 [4,1,0,8,0,6,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step250442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250443⟩, True.intro⟩, step250444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250445⟩, step250446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163505 : Forces 13 101 11 [4,1,0,8,0,6,0,3,10,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a41524e622414834618828c2),(2,p 0x19314918a41324e62231482c518820c2),(1,p 0x19294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step250447 : Forces 13 101 12 [4,1,0,8,0,6,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250448 : Forces 13 101 12 [4,1,11,8,0,6,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step250449 : Forces 13 101 12 [4,1,0,8,11,6,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step250450 : Forces 13 101 12 [4,1,0,8,0,6,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step250451 : Forces 13 101 12 [4,1,0,8,0,6,0,3,11,10,7,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163506 : Forces 13 101 11 [4,1,0,8,0,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step250447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250448⟩, True.intro⟩, step250449⟩, True.intro⟩, step250450⟩, True.intro⟩, step250451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97597 : Forces 13 101 10 [4,1,0,8,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step163501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163502⟩, True.intro⟩, step163503⟩, True.intro⟩, step163504⟩, True.intro⟩, step163505⟩, step163506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47640 : Forces 13 101 9 [4,1,0,8,0,6,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97597
  decide +kernel

theorem step163507 : Forces 13 101 11 [4,1,0,0,8,6,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step347345 : Forces 13 101 13 [4,1,10,0,8,6,0,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step347346 : Forces 13 101 13 [4,1,10,12,8,6,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step347347 : Forces 13 101 13 [4,1,10,0,8,6,12,3,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step347348 : Forces 13 101 13 [4,1,10,0,8,6,0,3,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347349 : Forces 13 101 13 [4,1,10,0,8,6,0,3,0,12,7,2] [] Required := by
  refine priced 40 [(1,p 0x64c4a0992730839478c41862083102),(2,p 0x64c4a0992730839468c41862082902),(5,p 0x264a504473982108)] ?_
  decide +kernel

theorem step250452 : Forces 13 101 12 [4,1,10,0,8,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step347345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347346⟩, True.intro⟩, True.intro⟩, step347347⟩, True.intro⟩, step347348⟩, step347349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163508 : Forces 13 101 11 [4,1,10,0,8,6,0,3,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step250452
  decide +kernel

theorem step163509 : Forces 13 101 11 [4,1,0,10,8,6,0,3,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step163510 : Forces 13 101 11 [4,1,0,0,8,6,10,3,0,0,7,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163511 : Forces 13 101 11 [4,1,0,0,8,6,0,3,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728d34618828c2),(527,p 0x19314918a41324e612728d2c518820c2)] ?_
  decide +kernel

theorem step250453 : Forces 13 101 12 [4,1,0,0,8,6,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step402998 : Forces 13 101 14 [4,1,11,0,8,6,0,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step402999 : Forces 13 101 14 [4,1,11,13,8,6,0,3,0,10,7,2] [] Required := by
  refine priced 10000 [(769,p 0x3262504c839841ca),(1539,p 0x1325282239cc)] ?_
  decide +kernel

theorem step403000 : Forces 13 101 14 [4,1,11,0,8,6,13,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step403001 : Forces 13 101 14 [4,1,11,0,8,6,0,3,13,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step347350 : Forces 13 101 13 [4,1,11,0,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step402998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402999⟩, True.intro⟩, True.intro⟩, step403000⟩, True.intro⟩, step403001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250454 : Forces 13 101 12 [4,1,11,0,8,6,0,3,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step347350
  decide +kernel

theorem step250455 : Forces 13 101 12 [4,1,0,11,8,6,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step250456 : Forces 13 101 12 [4,1,0,0,8,6,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step250457 : Forces 13 101 12 [4,1,0,0,8,6,0,3,11,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step163512 : Forces 13 101 11 [4,1,0,0,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step250453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250454⟩, step250455⟩, True.intro⟩, True.intro⟩, step250456⟩, True.intro⟩, step250457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97598 : Forces 13 101 10 [4,1,0,0,8,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step163507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163508⟩, step163509⟩, True.intro⟩, True.intro⟩, step163510⟩, True.intro⟩, step163511⟩, step163512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47641 : Forces 13 101 9 [4,1,0,0,8,6,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97598
  decide +kernel

theorem step47642 : Forces 13 101 9 [4,1,0,0,0,6,8,3,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x32c94940949c4a4c44d24418820c2),(370,p 0x32a92940949c4a4c44d24418820c2),(1111,p 0xca64a5034b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step47643 : Forces 13 101 9 [4,1,0,0,0,6,0,3,8,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d2c518820c2)] ?_
  decide +kernel

theorem step163513 : Forces 13 101 11 [4,1,0,0,0,6,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163514 : Forces 13 101 11 [4,1,10,0,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step250458 : Forces 13 101 12 [4,1,0,10,0,6,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250459 : Forces 13 101 12 [4,1,11,10,0,6,0,3,0,8,7,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step250460 : Forces 13 101 12 [4,1,0,10,11,6,0,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250461 : Forces 13 101 12 [4,1,0,10,0,6,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step250462 : Forces 13 101 12 [4,1,0,10,0,6,0,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163515 : Forces 13 101 11 [4,1,0,10,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step250458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250459⟩, True.intro⟩, step250460⟩, True.intro⟩, step250461⟩, True.intro⟩, step250462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250463 : Forces 13 101 12 [4,1,0,0,10,6,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250464 : Forces 13 101 12 [4,1,11,0,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step347351 : Forces 13 101 13 [4,1,0,11,10,6,0,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347352 : Forces 13 101 13 [4,1,12,11,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347353 : Forces 13 101 13 [4,1,0,11,10,6,12,3,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step347354 : Forces 13 101 13 [4,1,0,11,10,6,0,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250465 : Forces 13 101 12 [4,1,0,11,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step347351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347353⟩, True.intro⟩, step347354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250466 : Forces 13 101 12 [4,1,0,0,10,6,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step250467 : Forces 13 101 12 [4,1,0,0,10,6,0,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step163516 : Forces 13 101 11 [4,1,0,0,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step250463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250464⟩, step250465⟩, True.intro⟩, True.intro⟩, step250466⟩, True.intro⟩, step250467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163517 : Forces 13 101 11 [4,1,0,0,0,6,10,3,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a48e18c4)] ?_
  decide +kernel

theorem step163518 : Forces 13 101 11 [4,1,0,0,0,6,0,3,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97599 : Forces 13 101 10 [4,1,0,0,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step163513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163514⟩, step163515⟩, step163516⟩, True.intro⟩, step163517⟩, True.intro⟩, step163518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47644 : Forces 13 101 9 [4,1,0,0,0,6,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97599
  decide +kernel

theorem step20784 : Forces 13 101 8 [4,1,0,0,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step47638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47639⟩, step47640⟩, step47641⟩, True.intro⟩, step47642⟩, True.intro⟩, step47643⟩, step47644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9261 : Forces 13 101 7 [4,1,0,0,0,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step20777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20778⟩, step20779⟩, step20780⟩, True.intro⟩, step20781⟩, True.intro⟩, step20782⟩, step20783⟩, step20784⟩, True.intro⟩
  decide +kernel

end Pure13L101
