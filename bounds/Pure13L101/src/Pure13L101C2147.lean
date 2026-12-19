import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10006 : Forces 13 101 7 [3,4,0,0,0,1,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10007 : Forces 13 101 7 [3,4,6,0,0,1,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2c98941324e62268c41862082102),(834,p 0x32ca64a504483986922106)] ?_
  decide +kernel

theorem step10008 : Forces 13 101 7 [3,4,0,6,0,1,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(625,p 0xcb2c98941528e622414834618820c2),(208,p 0xcb2c94941120e61a314824418820c2),(417,p 0xcb2a92941120e61a314824418820c2),(2083,p 0x5ad6)] ?_
  decide +kernel

theorem step10009 : Forces 13 101 7 [3,4,0,0,6,1,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step10010 : Forces 13 101 7 [3,4,0,0,0,1,6,5,0,0,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step10011 : Forces 13 101 7 [3,4,0,0,0,1,0,5,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step48765 : Forces 13 101 9 [3,4,0,0,0,1,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48766 : Forces 13 101 9 [3,4,8,0,0,1,0,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941324e62268c41862083102),(2,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step48767 : Forces 13 101 9 [3,4,0,8,0,1,0,5,0,6,0,2] [] Required := by
  refine priced 9998 [(347,p 0x64c5a8c98941528e622414834618830c2),(139,p 0x64c5a8c98941528e622394824418820c2),(833,p 0x64c5a8b94941120e61e314824418820c2),(70,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step48768 : Forces 13 101 9 [3,4,0,0,8,1,0,5,0,6,0,2] [] Required := by
  refine priced 9997 [(588,p 0x64c5a8c98941528e612728f34618830c2),(588,p 0x64c5a8a94941120e60e728d24318818c2),(589,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step48769 : Forces 13 101 9 [3,4,0,0,0,1,8,5,0,6,0,2] [] Required := by
  refine priced 10003 [(435,p 0x64c5a8c98940c49c624c4d13c618830c2),(435,p 0x19316a2a4a503cd24418820c2),(434,p 0x19316a2a4a5034924318818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step48770 : Forces 13 101 9 [3,4,0,0,0,1,0,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99402 : Forces 13 101 10 [3,4,0,0,0,1,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99403 : Forces 13 101 10 [3,4,9,0,0,1,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step252761 : Forces 13 101 12 [3,4,0,9,0,1,0,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252762 : Forces 13 101 12 [3,4,11,9,0,1,0,5,0,6,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step252763 : Forces 13 101 12 [3,4,0,9,11,1,0,5,0,6,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step252764 : Forces 13 101 12 [3,4,0,9,0,1,11,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step252765 : Forces 13 101 12 [3,4,0,9,0,1,0,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step165484 : Forces 13 101 11 [3,4,0,9,0,1,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step252761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252762⟩, True.intro⟩, step252763⟩, True.intro⟩, step252764⟩, True.intro⟩, step252765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99404 : Forces 13 101 10 [3,4,0,9,0,1,0,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step165484
  decide +kernel

theorem step99405 : Forces 13 101 10 [3,4,0,0,9,1,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99406 : Forces 13 101 10 [3,4,0,0,0,1,9,5,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99407 : Forces 13 101 10 [3,4,0,0,0,1,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step48771 : Forces 13 101 9 [3,4,0,0,0,1,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step99402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99403⟩, step99404⟩, step99405⟩, True.intro⟩, step99406⟩, True.intro⟩, step99407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21411 : Forces 13 101 8 [3,4,0,0,0,1,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step48765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48766⟩, step48767⟩, step48768⟩, True.intro⟩, step48769⟩, True.intro⟩, step48770⟩, True.intro⟩, step48771⟩, True.intro⟩
  decide +kernel

theorem step10012 : Forces 13 101 7 [3,4,0,0,0,1,0,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step21411
  decide +kernel

theorem step99408 : Forces 13 101 10 [3,4,0,0,0,1,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165485 : Forces 13 101 11 [3,4,9,0,0,1,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step165486 : Forces 13 101 11 [3,4,9,10,0,1,0,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step348788 : Forces 13 101 13 [3,4,9,0,10,1,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348789 : Forces 13 101 13 [3,4,9,12,10,1,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348790 : Forces 13 101 13 [3,4,9,0,10,1,12,5,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step432019 : Forces 13 101 15 [3,4,9,0,10,1,0,5,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step432020 : Forces 13 101 15 [3,4,9,14,10,1,0,5,12,0,6,2] [] Required := by
  refine priced 5001 [(345,p 0xc98a48c520992730939439c8),(517,p 0x294a2239cc)] ?_
  decide +kernel

theorem step432021 : Forces 13 101 15 [3,4,9,0,10,1,14,5,12,0,6,2] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c52078c41862083102),(2353,p 0xb5282108)] ?_
  decide +kernel

theorem step444484 : Forces 13 101 16 [3,4,9,0,10,1,0,5,12,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step444485 : Forces 13 101 16 [3,4,9,15,10,1,0,5,12,14,6,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step444486 : Forces 13 101 16 [3,4,9,0,10,1,15,5,12,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step432022 : Forces 13 101 15 [3,4,9,0,10,1,0,5,12,14,6,2] [] Required := by
  refine splitGap ?_ step444484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444485⟩, True.intro⟩, True.intro⟩, step444486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403746 : Forces 13 101 14 [3,4,9,0,10,1,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step432019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432020⟩, True.intro⟩, True.intro⟩, step432021⟩, True.intro⟩, True.intro⟩, step432022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348791 : Forces 13 101 13 [3,4,9,0,10,1,0,5,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step403746
  decide +kernel

theorem step432023 : Forces 13 101 15 [3,4,9,0,10,1,0,5,0,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step432024 : Forces 13 101 15 [3,4,9,14,10,1,0,5,0,12,6,2] [] Required := by
  refine priced 10001 [(335,p 0x64c4a0992730839441c8),(439,p 0x3262504c939841ca),(105,p 0x32625044839841ca),(167,p 0x1525282241cc),(460,p 0x1325282241cc)] ?_
  decide +kernel

theorem step432025 : Forces 13 101 15 [3,4,9,0,10,1,14,5,0,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step432026 : Forces 13 101 15 [3,4,9,0,10,1,0,5,14,12,6,2] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step403747 : Forces 13 101 14 [3,4,9,0,10,1,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step432023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432024⟩, True.intro⟩, True.intro⟩, step432025⟩, True.intro⟩, step432026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348792 : Forces 13 101 13 [3,4,9,0,10,1,0,5,0,12,6,2] [] Required := by
  refine advance 1 3 ?_ step403747
  decide +kernel

theorem step252766 : Forces 13 101 12 [3,4,9,0,10,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step348788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348789⟩, True.intro⟩, True.intro⟩, step348790⟩, True.intro⟩, step348791⟩, step348792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165487 : Forces 13 101 11 [3,4,9,0,10,1,0,5,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step252766
  decide +kernel

theorem step165488 : Forces 13 101 11 [3,4,9,0,0,1,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step252767 : Forces 13 101 12 [3,4,9,0,0,1,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step348793 : Forces 13 101 13 [3,4,9,11,0,1,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348794 : Forces 13 101 13 [3,4,9,11,12,1,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348795 : Forces 13 101 13 [3,4,9,11,0,1,12,5,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step348796 : Forces 13 101 13 [3,4,9,11,0,1,0,5,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step252768 : Forces 13 101 12 [3,4,9,11,0,1,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step348793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348794⟩, True.intro⟩, step348795⟩, True.intro⟩, True.intro⟩, step348796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252769 : Forces 13 101 12 [3,4,9,0,11,1,0,5,10,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520992730839468c41862083102),(3,p 0xc98a48c520992730839468c41842082102),(4,p 0x52943c73982108)] ?_
  decide +kernel

theorem step252770 : Forces 13 101 12 [3,4,9,0,0,1,11,5,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step252771 : Forces 13 101 12 [3,4,9,0,0,1,0,5,10,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1320e61e68841842082102),(714,p 0xf1ce61a2108),(714,p 0x1a2108)] ?_
  decide +kernel

theorem step165489 : Forces 13 101 11 [3,4,9,0,0,1,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step252767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252768⟩, step252769⟩, True.intro⟩, step252770⟩, True.intro⟩, True.intro⟩, step252771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165490 : Forces 13 101 11 [3,4,9,0,0,1,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step99409 : Forces 13 101 10 [3,4,9,0,0,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step165485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165486⟩, step165487⟩, True.intro⟩, step165488⟩, True.intro⟩, step165489⟩, step165490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165491 : Forces 13 101 11 [3,4,0,9,0,1,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165492 : Forces 13 101 11 [3,4,10,9,0,1,0,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165493 : Forces 13 101 11 [3,4,0,9,10,1,0,5,0,0,6,2] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step348797 : Forces 13 101 13 [3,4,0,9,0,1,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348798 : Forces 13 101 13 [3,4,12,9,0,1,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step348799 : Forces 13 101 13 [3,4,0,9,12,1,10,5,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32a92940949c4a4c24418820c2),(1,p 0xca64a501c318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step348800 : Forces 13 101 13 [3,4,0,9,0,1,10,5,12,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x1931491e394824418820c2),(556,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step348801 : Forces 13 101 13 [3,4,0,9,0,1,10,5,0,12,6,2] [] Required := by
  refine priced 73 [(3,p 0x64c4a0624e31262641483c618830c2),(1,p 0x1325281e314824318818c2),(10,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step252772 : Forces 13 101 12 [3,4,0,9,0,1,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step348797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348798⟩, True.intro⟩, step348799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348800⟩, step348801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165494 : Forces 13 101 11 [3,4,0,9,0,1,10,5,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step252772
  decide +kernel

theorem step252773 : Forces 13 101 12 [3,4,0,9,0,1,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252774 : Forces 13 101 12 [3,4,11,9,0,1,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step252775 : Forces 13 101 12 [3,4,0,9,11,1,0,5,10,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252776 : Forces 13 101 12 [3,4,0,9,0,1,11,5,10,0,6,2] [] Required := by
  refine priced 9997 [(185,p 0xc98a48c520528e294626414834618830c2),(741,p 0x326292294822314824418820c2),(555,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step252777 : Forces 13 101 12 [3,4,0,9,0,1,0,5,10,11,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165495 : Forces 13 101 11 [3,4,0,9,0,1,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step252773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252774⟩, True.intro⟩, step252775⟩, True.intro⟩, step252776⟩, True.intro⟩, True.intro⟩, step252777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252778 : Forces 13 101 12 [3,4,0,9,0,1,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252779 : Forces 13 101 12 [3,4,11,9,0,1,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252780 : Forces 13 101 12 [3,4,0,9,11,1,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step252781 : Forces 13 101 12 [3,4,0,9,0,1,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step252782 : Forces 13 101 12 [3,4,0,9,0,1,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step165496 : Forces 13 101 11 [3,4,0,9,0,1,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step252778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252779⟩, True.intro⟩, step252780⟩, True.intro⟩, step252781⟩, True.intro⟩, step252782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99410 : Forces 13 101 10 [3,4,0,9,0,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step165491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165492⟩, True.intro⟩, step165493⟩, True.intro⟩, step165494⟩, True.intro⟩, step165495⟩, step165496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252783 : Forces 13 101 12 [3,4,0,0,9,1,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348802 : Forces 13 101 13 [3,4,11,0,9,1,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348803 : Forces 13 101 13 [3,4,11,12,9,1,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step348804 : Forces 13 101 13 [3,4,11,0,9,1,12,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step403748 : Forces 13 101 14 [3,4,11,0,9,1,0,5,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403749 : Forces 13 101 14 [3,4,11,13,9,1,0,5,12,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403750 : Forces 13 101 14 [3,4,11,0,9,1,13,5,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step432027 : Forces 13 101 15 [3,4,11,0,9,1,0,5,12,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step432028 : Forces 13 101 15 [3,4,11,14,9,1,0,5,12,13,6,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step432029 : Forces 13 101 15 [3,4,11,0,9,1,14,5,12,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step403751 : Forces 13 101 14 [3,4,11,0,9,1,0,5,12,13,6,2] [] Required := by
  refine splitGap ?_ step432027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432028⟩, True.intro⟩, True.intro⟩, step432029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348805 : Forces 13 101 13 [3,4,11,0,9,1,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step403748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403749⟩, True.intro⟩, True.intro⟩, step403750⟩, True.intro⟩, True.intro⟩, step403751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348806 : Forces 13 101 13 [3,4,11,0,9,1,0,5,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step252784 : Forces 13 101 12 [3,4,11,0,9,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step348802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348803⟩, True.intro⟩, True.intro⟩, step348804⟩, True.intro⟩, step348805⟩, step348806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252785 : Forces 13 101 12 [3,4,0,11,9,1,0,5,0,0,6,2] [] Required := by
  refine priced 5000 [(91,p 0x1964c4a0c98730a39449c83c618830c2),(318,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step252786 : Forces 13 101 12 [3,4,0,0,9,1,11,5,0,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step348807 : Forces 13 101 13 [3,4,0,0,9,1,0,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348808 : Forces 13 101 13 [3,4,12,0,9,1,0,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step348809 : Forces 13 101 13 [3,4,0,12,9,1,0,5,11,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step348810 : Forces 13 101 13 [3,4,0,0,9,1,12,5,11,0,6,2] [] Required := by
  refine priced 9998 [(312,p 0x64c5246290294714a31134618830c2),(938,p 0x19314914a40d24418820c2),(625,p 0x18c6)] ?_
  decide +kernel

theorem step348811 : Forces 13 101 13 [3,4,0,0,9,1,0,5,11,12,6,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step252787 : Forces 13 101 12 [3,4,0,0,9,1,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step348807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348808⟩, step348809⟩, True.intro⟩, True.intro⟩, step348810⟩, True.intro⟩, True.intro⟩, step348811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348812 : Forces 13 101 13 [3,4,0,0,9,1,0,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348813 : Forces 13 101 13 [3,4,12,0,9,1,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step348814 : Forces 13 101 13 [3,4,0,12,9,1,0,5,0,11,6,2] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step348815 : Forces 13 101 13 [3,4,0,0,9,1,12,5,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step348816 : Forces 13 101 13 [3,4,0,0,9,1,0,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step252788 : Forces 13 101 12 [3,4,0,0,9,1,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step348812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348813⟩, step348814⟩, True.intro⟩, True.intro⟩, step348815⟩, True.intro⟩, step348816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165497 : Forces 13 101 11 [3,4,0,0,9,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step252783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252784⟩, step252785⟩, True.intro⟩, True.intro⟩, step252786⟩, True.intro⟩, step252787⟩, step252788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99411 : Forces 13 101 10 [3,4,0,0,9,1,0,5,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step165497
  decide +kernel

theorem step99412 : Forces 13 101 10 [3,4,0,0,0,1,9,5,0,0,6,2] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c44f24418820c2),(313,p 0x32a92940949c4a4c44d24418820c2),(156,p 0xca64a503cd24318818c2),(938,p 0xca64a503491c318818c2),(1093,p 0x2108)] ?_
  decide +kernel

theorem step165498 : Forces 13 101 11 [3,4,0,0,0,1,0,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165499 : Forces 13 101 11 [3,4,10,0,0,1,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step252789 : Forces 13 101 12 [3,4,0,10,0,1,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348817 : Forces 13 101 13 [3,4,11,10,0,1,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348818 : Forces 13 101 13 [3,4,11,10,12,1,0,5,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939439c8),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step348819 : Forces 13 101 13 [3,4,11,10,0,1,12,5,9,0,6,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step348820 : Forces 13 101 13 [3,4,11,10,0,1,0,5,9,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step252790 : Forces 13 101 12 [3,4,11,10,0,1,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step348817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348818⟩, True.intro⟩, step348819⟩, True.intro⟩, True.intro⟩, step348820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252791 : Forces 13 101 12 [3,4,0,10,11,1,0,5,9,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0xc98a48c520a94730939439c834618830c2),(263,p 0xc98a48c520992730939439c834418820c2),(527,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step252792 : Forces 13 101 12 [3,4,0,10,0,1,11,5,9,0,6,2] [] Required := by
  refine priced 9997 [(185,p 0xc98a48c520528e294626414834618830c2),(741,p 0x326292294822314824418820c2),(555,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step252793 : Forces 13 101 12 [3,4,0,10,0,1,0,5,9,11,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165500 : Forces 13 101 11 [3,4,0,10,0,1,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step252789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252790⟩, True.intro⟩, step252791⟩, True.intro⟩, step252792⟩, True.intro⟩, True.intro⟩, step252793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165501 : Forces 13 101 11 [3,4,0,0,10,1,0,5,9,0,6,2] [] Required := by
  refine priced 10001 [(682,p 0x19314918a41528e612728f34618830c2),(227,p 0x19314918a41324e610728d24418818c2),(455,p 0xa52818c6),(227,p 0x18c6)] ?_
  decide +kernel

theorem step165502 : Forces 13 101 11 [3,4,0,0,0,1,10,5,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step165503 : Forces 13 101 11 [3,4,0,0,0,1,0,5,9,10,6,2] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4d13c618830c2),(128,p 0x2e59cc45134618830c2),(45,p 0x2a51cc44f34618830c2),(21,p 0x2241cc44f34418820c2),(12,p 0x2241cc44d24418820c2),(907,p 0x2241cc3cd24418820c2),(21,p 0x2241cc3cd24318818c2),(317,p 0x2241cc3cd1c318818c2),(66,p 0x2241cc3491c318818c2),(140,p 0x1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99413 : Forces 13 101 10 [3,4,0,0,0,1,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step165498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165499⟩, step165500⟩, step165501⟩, True.intro⟩, step165502⟩, True.intro⟩, True.intro⟩, step165503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165504 : Forces 13 101 11 [3,4,0,0,0,1,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165505 : Forces 13 101 11 [3,4,10,0,0,1,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step252794 : Forces 13 101 12 [3,4,0,10,0,1,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252795 : Forces 13 101 12 [3,4,11,10,0,1,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step403752 : Forces 13 101 14 [3,4,0,10,11,1,0,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403753 : Forces 13 101 14 [3,4,13,10,11,1,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403754 : Forces 13 101 14 [3,4,0,10,11,1,13,5,0,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5024318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step403755 : Forces 13 101 14 [3,4,0,10,11,1,0,5,13,9,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step348821 : Forces 13 101 13 [3,4,0,10,11,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step403752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403754⟩, True.intro⟩, step403755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252796 : Forces 13 101 12 [3,4,0,10,11,1,0,5,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step348821
  decide +kernel

theorem step252797 : Forces 13 101 12 [3,4,0,10,0,1,11,5,0,9,6,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step252798 : Forces 13 101 12 [3,4,0,10,0,1,0,5,11,9,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165506 : Forces 13 101 11 [3,4,0,10,0,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step252794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252795⟩, True.intro⟩, step252796⟩, True.intro⟩, step252797⟩, True.intro⟩, step252798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348822 : Forces 13 101 13 [3,4,0,0,10,1,0,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step403756 : Forces 13 101 14 [3,4,12,0,10,1,0,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step432030 : Forces 13 101 15 [3,4,12,13,10,1,0,5,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step432031 : Forces 13 101 15 [3,4,12,13,10,1,14,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step432032 : Forces 13 101 15 [3,4,12,13,10,1,0,5,14,9,6,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step403757 : Forces 13 101 14 [3,4,12,13,10,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step432030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432031⟩, True.intro⟩, step432032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403758 : Forces 13 101 14 [3,4,12,0,10,1,13,5,0,9,6,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step432033 : Forces 13 101 15 [3,4,12,0,10,1,0,5,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step432034 : Forces 13 101 15 [3,4,12,14,10,1,0,5,13,9,6,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step432035 : Forces 13 101 15 [3,4,12,0,10,1,14,5,13,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step403759 : Forces 13 101 14 [3,4,12,0,10,1,0,5,13,9,6,2] [] Required := by
  refine splitGap ?_ step432033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432034⟩, True.intro⟩, True.intro⟩, step432035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348823 : Forces 13 101 13 [3,4,12,0,10,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step403756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403757⟩, True.intro⟩, True.intro⟩, step403758⟩, True.intro⟩, step403759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403760 : Forces 13 101 14 [3,4,0,12,10,1,0,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403761 : Forces 13 101 14 [3,4,13,12,10,1,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403762 : Forces 13 101 14 [3,4,0,12,10,1,13,5,0,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5024318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step403763 : Forces 13 101 14 [3,4,0,12,10,1,0,5,13,9,6,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step348824 : Forces 13 101 13 [3,4,0,12,10,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step403760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403762⟩, True.intro⟩, step403763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348825 : Forces 13 101 13 [3,4,0,0,10,1,12,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step348826 : Forces 13 101 13 [3,4,0,0,10,1,0,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step252799 : Forces 13 101 12 [3,4,0,0,10,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step348822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348823⟩, step348824⟩, True.intro⟩, True.intro⟩, step348825⟩, True.intro⟩, step348826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165507 : Forces 13 101 11 [3,4,0,0,10,1,0,5,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step252799
  decide +kernel

theorem step165508 : Forces 13 101 11 [3,4,0,0,0,1,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step165509 : Forces 13 101 11 [3,4,0,0,0,1,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step99414 : Forces 13 101 10 [3,4,0,0,0,1,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step165504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165505⟩, step165506⟩, step165507⟩, True.intro⟩, step165508⟩, True.intro⟩, step165509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48772 : Forces 13 101 9 [3,4,0,0,0,1,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step99408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99409⟩, step99410⟩, step99411⟩, True.intro⟩, step99412⟩, True.intro⟩, step99413⟩, step99414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21412 : Forces 13 101 8 [3,4,0,0,0,1,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48772
  decide +kernel

theorem step10013 : Forces 13 101 7 [3,4,0,0,0,1,0,5,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21412
  decide +kernel

theorem step3982 : Forces 13 101 6 [3,4,0,0,0,1,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step10006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10007⟩, step10008⟩, step10009⟩, True.intro⟩, step10010⟩, True.intro⟩, step10011⟩, step10012⟩, step10013⟩, True.intro⟩
  decide +kernel

end Pure13L101
