import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60515 : Forces 13 101 10 [1,6,0,0,0,4,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113085 : Forces 13 101 11 [1,6,9,0,0,4,0,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step180700 : Forces 13 101 12 [1,6,9,10,0,4,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step180701 : Forces 13 101 12 [1,6,9,10,11,4,0,2,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step180702 : Forces 13 101 12 [1,6,9,10,0,4,11,2,0,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step268584 : Forces 13 101 13 [1,6,9,10,0,4,0,2,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step268585 : Forces 13 101 13 [1,6,9,10,12,4,0,2,11,0,5,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step268586 : Forces 13 101 13 [1,6,9,10,0,4,12,2,11,0,5,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step268587 : Forces 13 101 13 [1,6,9,10,0,4,0,2,11,12,5,3] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step180703 : Forces 13 101 12 [1,6,9,10,0,4,0,2,11,0,5,3] [] Required := by
  refine splitGap ?_ step268584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268585⟩, True.intro⟩, step268586⟩, True.intro⟩, True.intro⟩, step268587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180704 : Forces 13 101 12 [1,6,9,10,0,4,0,2,0,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step113086 : Forces 13 101 11 [1,6,9,10,0,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180701⟩, True.intro⟩, step180702⟩, True.intro⟩, step180703⟩, step180704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180705 : Forces 13 101 12 [1,6,9,0,10,4,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180706 : Forces 13 101 12 [1,6,9,11,10,4,0,2,0,0,5,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180707 : Forces 13 101 12 [1,6,9,0,10,4,11,2,0,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step268588 : Forces 13 101 13 [1,6,9,0,10,4,0,2,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step268589 : Forces 13 101 13 [1,6,9,12,10,4,0,2,11,0,5,3] [] Required := by
  refine priced 9999 [(333,p 0xc98a48c520b94730939441c8),(667,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step268590 : Forces 13 101 13 [1,6,9,0,10,4,12,2,11,0,5,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step268591 : Forces 13 101 13 [1,6,9,0,10,4,0,2,11,12,5,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step180708 : Forces 13 101 12 [1,6,9,0,10,4,0,2,11,0,5,3] [] Required := by
  refine splitGap ?_ step268588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268589⟩, True.intro⟩, True.intro⟩, step268590⟩, True.intro⟩, True.intro⟩, step268591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180709 : Forces 13 101 12 [1,6,9,0,10,4,0,2,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step113087 : Forces 13 101 11 [1,6,9,0,10,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180706⟩, True.intro⟩, True.intro⟩, step180707⟩, True.intro⟩, step180708⟩, step180709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113088 : Forces 13 101 11 [1,6,9,0,0,4,10,2,0,0,5,3] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step180710 : Forces 13 101 12 [1,6,9,0,0,4,0,2,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step358042 : Forces 13 101 14 [1,6,9,11,0,4,0,2,10,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step358043 : Forces 13 101 14 [1,6,9,11,13,4,0,2,10,0,5,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step358044 : Forces 13 101 14 [1,6,9,11,0,4,13,2,10,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step358045 : Forces 13 101 14 [1,6,9,11,0,4,0,2,10,13,5,3] [] Required := by
  refine priced 8 [(1,p 0x2649cc4462903146)] ?_
  decide +kernel

theorem step268592 : Forces 13 101 13 [1,6,9,11,0,4,0,2,10,0,5,3] [] Required := by
  refine splitGap ?_ step358042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358043⟩, True.intro⟩, step358044⟩, True.intro⟩, True.intro⟩, step358045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180711 : Forces 13 101 12 [1,6,9,11,0,4,0,2,10,0,5,3] [] Required := by
  refine advance 7 9 ?_ step268592
  decide +kernel

theorem step180712 : Forces 13 101 12 [1,6,9,0,11,4,0,2,10,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step180713 : Forces 13 101 12 [1,6,9,0,0,4,11,2,10,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step180714 : Forces 13 101 12 [1,6,9,0,0,4,0,2,10,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step113089 : Forces 13 101 11 [1,6,9,0,0,4,0,2,10,0,5,3] [] Required := by
  refine splitGap ?_ step180710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180711⟩, step180712⟩, True.intro⟩, step180713⟩, True.intro⟩, True.intro⟩, step180714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113090 : Forces 13 101 11 [1,6,9,0,0,4,0,2,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step60516 : Forces 13 101 10 [1,6,9,0,0,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step113085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113086⟩, step113087⟩, True.intro⟩, step113088⟩, True.intro⟩, step113089⟩, step113090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113091 : Forces 13 101 11 [1,6,0,9,0,4,0,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180715 : Forces 13 101 12 [1,6,10,9,0,4,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step180716 : Forces 13 101 12 [1,6,10,9,11,4,0,2,0,0,5,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180717 : Forces 13 101 12 [1,6,10,9,0,4,11,2,0,0,5,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step268593 : Forces 13 101 13 [1,6,10,9,0,4,0,2,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step268594 : Forces 13 101 13 [1,6,10,9,12,4,0,2,11,0,5,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step268595 : Forces 13 101 13 [1,6,10,9,0,4,12,2,11,0,5,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step268596 : Forces 13 101 13 [1,6,10,9,0,4,0,2,11,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step180718 : Forces 13 101 12 [1,6,10,9,0,4,0,2,11,0,5,3] [] Required := by
  refine splitGap ?_ step268593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268594⟩, True.intro⟩, step268595⟩, True.intro⟩, True.intro⟩, step268596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180719 : Forces 13 101 12 [1,6,10,9,0,4,0,2,0,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step113092 : Forces 13 101 11 [1,6,10,9,0,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180716⟩, True.intro⟩, step180717⟩, True.intro⟩, step180718⟩, step180719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180720 : Forces 13 101 12 [1,6,0,9,10,4,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180721 : Forces 13 101 12 [1,6,11,9,10,4,0,2,0,0,5,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180722 : Forces 13 101 12 [1,6,0,9,10,4,11,2,0,0,5,3] [] Required := by
  refine priced 73 [(1,p 0xcb26250312718930a4944a4844818840c2),(1,p 0xcb26250312718930a4944a4844618830c2),(1,p 0xcb2625031271693094944a4844618830c2),(9,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step180723 : Forces 13 101 12 [1,6,0,9,10,4,0,2,11,0,5,3] [] Required := by
  refine priced 9997 [(345,p 0xc98a48c520a94730939441c834618830c2),(86,p 0x64c52462904c939841ca34618830c2),(603,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step180724 : Forces 13 101 12 [1,6,0,9,10,4,0,2,0,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step113093 : Forces 13 101 11 [1,6,0,9,10,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180722⟩, True.intro⟩, step180723⟩, step180724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180725 : Forces 13 101 12 [1,6,0,9,0,4,10,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180726 : Forces 13 101 12 [1,6,11,9,0,4,10,2,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a0314a),(1,p 0x154c94a0314a)] ?_
  decide +kernel

theorem step180727 : Forces 13 101 12 [1,6,0,9,11,4,10,2,0,0,5,3] [] Required := by
  refine priced 73 [(1,p 0xcb26250312718930a4944a4844818840c2),(1,p 0xcb26250312718930a4944a4844618830c2),(1,p 0xcb2625031271693094944a4844618830c2),(9,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step180728 : Forces 13 101 12 [1,6,0,9,0,4,10,2,11,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step180729 : Forces 13 101 12 [1,6,0,9,0,4,10,2,0,11,5,3] [] Required := by
  refine collision 5 8 9 11 16 ?_
  decide +kernel

theorem step113094 : Forces 13 101 11 [1,6,0,9,0,4,10,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180726⟩, True.intro⟩, step180727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180728⟩, step180729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180730 : Forces 13 101 12 [1,6,0,9,0,4,0,2,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358046 : Forces 13 101 14 [1,6,11,9,0,4,0,2,10,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step358047 : Forces 13 101 14 [1,6,11,9,13,4,0,2,10,0,5,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step358048 : Forces 13 101 14 [1,6,11,9,0,4,13,2,10,0,5,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358049 : Forces 13 101 14 [1,6,11,9,0,4,0,2,10,13,5,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step268597 : Forces 13 101 13 [1,6,11,9,0,4,0,2,10,0,5,3] [] Required := by
  refine splitGap ?_ step358046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358047⟩, True.intro⟩, step358048⟩, True.intro⟩, True.intro⟩, step358049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180731 : Forces 13 101 12 [1,6,11,9,0,4,0,2,10,0,5,3] [] Required := by
  refine advance 7 9 ?_ step268597
  decide +kernel

theorem step180732 : Forces 13 101 12 [1,6,0,9,11,4,0,2,10,0,5,3] [] Required := by
  refine priced 9997 [(345,p 0xc98a48c520a94730939441c834618830c2),(86,p 0x64c52462904c939841ca34618830c2),(603,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step180733 : Forces 13 101 12 [1,6,0,9,0,4,11,2,10,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step180734 : Forces 13 101 12 [1,6,0,9,0,4,0,2,10,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step113095 : Forces 13 101 11 [1,6,0,9,0,4,0,2,10,0,5,3] [] Required := by
  refine splitGap ?_ step180730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180731⟩, True.intro⟩, step180732⟩, True.intro⟩, step180733⟩, True.intro⟩, True.intro⟩, step180734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180735 : Forces 13 101 12 [1,6,0,9,0,4,0,2,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180736 : Forces 13 101 12 [1,6,11,9,0,4,0,2,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step180737 : Forces 13 101 12 [1,6,0,9,11,4,0,2,0,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step180738 : Forces 13 101 12 [1,6,0,9,0,4,11,2,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step180739 : Forces 13 101 12 [1,6,0,9,0,4,0,2,11,10,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step113096 : Forces 13 101 11 [1,6,0,9,0,4,0,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step180735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180736⟩, True.intro⟩, step180737⟩, True.intro⟩, step180738⟩, True.intro⟩, step180739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60517 : Forces 13 101 10 [1,6,0,9,0,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step113091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113092⟩, True.intro⟩, step113093⟩, True.intro⟩, step113094⟩, True.intro⟩, step113095⟩, step113096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113097 : Forces 13 101 11 [1,6,0,0,9,4,0,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180740 : Forces 13 101 12 [1,6,10,0,9,4,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180741 : Forces 13 101 12 [1,6,10,11,9,4,0,2,0,0,5,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180742 : Forces 13 101 12 [1,6,10,0,9,4,11,2,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step180743 : Forces 13 101 12 [1,6,10,0,9,4,0,2,11,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step180744 : Forces 13 101 12 [1,6,10,0,9,4,0,2,0,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step113098 : Forces 13 101 11 [1,6,10,0,9,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180741⟩, True.intro⟩, True.intro⟩, step180742⟩, True.intro⟩, step180743⟩, step180744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180745 : Forces 13 101 12 [1,6,0,10,9,4,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180746 : Forces 13 101 12 [1,6,11,10,9,4,0,2,0,0,5,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180747 : Forces 13 101 12 [1,6,0,10,9,4,11,2,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step180748 : Forces 13 101 12 [1,6,0,10,9,4,0,2,11,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step180749 : Forces 13 101 12 [1,6,0,10,9,4,0,2,0,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step113099 : Forces 13 101 11 [1,6,0,10,9,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180747⟩, True.intro⟩, step180748⟩, step180749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113100 : Forces 13 101 11 [1,6,0,0,9,4,10,2,0,0,5,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step180750 : Forces 13 101 12 [1,6,0,0,9,4,0,2,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step408399 : Forces 13 101 15 [1,6,11,0,9,4,0,2,10,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408400 : Forces 13 101 15 [1,6,11,14,9,4,0,2,10,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step408401 : Forces 13 101 15 [1,6,11,0,9,4,14,2,10,0,5,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step408402 : Forces 13 101 15 [1,6,11,0,9,4,0,2,10,14,5,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102)] ?_
  decide +kernel

theorem step358050 : Forces 13 101 14 [1,6,11,0,9,4,0,2,10,0,5,3] [] Required := by
  refine splitGap ?_ step408399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408400⟩, True.intro⟩, True.intro⟩, step408401⟩, True.intro⟩, True.intro⟩, step408402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268598 : Forces 13 101 13 [1,6,11,0,9,4,0,2,10,0,5,3] [] Required := by
  refine advance 4 6 ?_ step358050
  decide +kernel

theorem step180751 : Forces 13 101 12 [1,6,11,0,9,4,0,2,10,0,5,3] [] Required := by
  refine advance 7 9 ?_ step268598
  decide +kernel

theorem step180752 : Forces 13 101 12 [1,6,0,11,9,4,0,2,10,0,5,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520a92730939439c834618830c2),(536,p 0xc98a48c520992730839439c834418820c2),(178,p 0x64c52462904c939839ca34418820c2)] ?_
  decide +kernel

theorem step180753 : Forces 13 101 12 [1,6,0,0,9,4,11,2,10,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step180754 : Forces 13 101 12 [1,6,0,0,9,4,0,2,10,11,5,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step113101 : Forces 13 101 11 [1,6,0,0,9,4,0,2,10,0,5,3] [] Required := by
  refine splitGap ?_ step180750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180751⟩, step180752⟩, True.intro⟩, True.intro⟩, step180753⟩, True.intro⟩, True.intro⟩, step180754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180755 : Forces 13 101 12 [1,6,0,0,9,4,0,2,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180756 : Forces 13 101 12 [1,6,11,0,9,4,0,2,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step268599 : Forces 13 101 13 [1,6,0,11,9,4,0,2,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268600 : Forces 13 101 13 [1,6,12,11,9,4,0,2,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step268601 : Forces 13 101 13 [1,6,0,11,9,4,12,2,0,10,5,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step268602 : Forces 13 101 13 [1,6,0,11,9,4,0,2,12,10,5,3] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step180757 : Forces 13 101 12 [1,6,0,11,9,4,0,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step268599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268601⟩, True.intro⟩, step268602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180758 : Forces 13 101 12 [1,6,0,0,9,4,11,2,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step180759 : Forces 13 101 12 [1,6,0,0,9,4,0,2,11,10,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step113102 : Forces 13 101 11 [1,6,0,0,9,4,0,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step180755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180756⟩, step180757⟩, True.intro⟩, True.intro⟩, step180758⟩, True.intro⟩, step180759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60518 : Forces 13 101 10 [1,6,0,0,9,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step113097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113098⟩, step113099⟩, True.intro⟩, True.intro⟩, step113100⟩, True.intro⟩, step113101⟩, step113102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60519 : Forces 13 101 10 [1,6,0,0,0,4,9,2,0,0,5,3] [] Required := by
  refine priced 10001 [(43,p 0x32c98940c49c624c4d344818840c2),(427,p 0x32c98940c49c624c4d13c618830c2),(256,p 0xca64a5034b24318818c2),(471,p 0xca64a5034924318818c2),(256,p 0xca64a503491c318818c2)] ?_
  decide +kernel

theorem step113103 : Forces 13 101 11 [1,6,0,0,0,4,0,2,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step268603 : Forces 13 101 13 [1,6,10,0,0,4,0,2,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step358051 : Forces 13 101 14 [1,6,10,12,0,4,0,2,9,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step358052 : Forces 13 101 14 [1,6,10,12,13,4,0,2,9,0,5,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step358053 : Forces 13 101 14 [1,6,10,12,0,4,13,2,9,0,5,3] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step358054 : Forces 13 101 14 [1,6,10,12,0,4,0,2,9,13,5,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step268604 : Forces 13 101 13 [1,6,10,12,0,4,0,2,9,0,5,3] [] Required := by
  refine splitGap ?_ step358051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358052⟩, True.intro⟩, step358053⟩, True.intro⟩, True.intro⟩, step358054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268605 : Forces 13 101 13 [1,6,10,0,12,4,0,2,9,0,5,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step268606 : Forces 13 101 13 [1,6,10,0,0,4,12,2,9,0,5,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step268607 : Forces 13 101 13 [1,6,10,0,0,4,0,2,9,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step180760 : Forces 13 101 12 [1,6,10,0,0,4,0,2,9,0,5,3] [] Required := by
  refine splitGap ?_ step268603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268604⟩, step268605⟩, True.intro⟩, step268606⟩, True.intro⟩, True.intro⟩, step268607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113104 : Forces 13 101 11 [1,6,10,0,0,4,0,2,9,0,5,3] [] Required := by
  refine advance 7 9 ?_ step180760
  decide +kernel

theorem step113105 : Forces 13 101 11 [1,6,0,10,0,4,0,2,9,0,5,3] [] Required := by
  refine priced 9998 [(172,p 0x19314918a41728e626414834618830c2),(173,p 0x19314918a41524e626414834618830c2),(689,p 0x19314918a41324e62231482c418820c2),(1035,p 0x18c6)] ?_
  decide +kernel

theorem step113106 : Forces 13 101 11 [1,6,0,0,10,4,0,2,9,0,5,3] [] Required := by
  refine priced 9997 [(357,p 0x19314918a41524e612729134618830c2),(714,p 0x19314918a41324e610728d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step113107 : Forces 13 101 11 [1,6,0,0,0,4,10,2,9,0,5,3] [] Required := by
  refine priced 9998 [(526,p 0x19314918a40c51c528c4d134518828c2),(351,p 0x64c524629044d24418820c2),(1053,p 0x1648e18c4),(526,p 0x1218c6)] ?_
  decide +kernel

theorem step113108 : Forces 13 101 11 [1,6,0,0,0,4,0,2,9,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60520 : Forces 13 101 10 [1,6,0,0,0,4,0,2,9,0,5,3] [] Required := by
  refine splitGap ?_ step113103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113104⟩, step113105⟩, step113106⟩, True.intro⟩, step113107⟩, True.intro⟩, True.intro⟩, step113108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113109 : Forces 13 101 11 [1,6,0,0,0,4,0,2,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113110 : Forces 13 101 11 [1,6,10,0,0,4,0,2,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step180761 : Forces 13 101 12 [1,6,0,10,0,4,0,2,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180762 : Forces 13 101 12 [1,6,11,10,0,4,0,2,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step268608 : Forces 13 101 13 [1,6,0,10,11,4,0,2,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358055 : Forces 13 101 14 [1,6,12,10,11,4,0,2,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step358056 : Forces 13 101 14 [1,6,12,10,11,4,13,2,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step358057 : Forces 13 101 14 [1,6,12,10,11,4,0,2,13,9,5,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step268609 : Forces 13 101 13 [1,6,12,10,11,4,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step358055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358056⟩, True.intro⟩, step358057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268610 : Forces 13 101 13 [1,6,0,10,11,4,12,2,0,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268611 : Forces 13 101 13 [1,6,0,10,11,4,0,2,12,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180763 : Forces 13 101 12 [1,6,0,10,11,4,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step268608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268610⟩, True.intro⟩, step268611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180764 : Forces 13 101 12 [1,6,0,10,0,4,11,2,0,9,5,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step180765 : Forces 13 101 12 [1,6,0,10,0,4,0,2,11,9,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step113111 : Forces 13 101 11 [1,6,0,10,0,4,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step180761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180762⟩, True.intro⟩, step180763⟩, True.intro⟩, step180764⟩, True.intro⟩, step180765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113112 : Forces 13 101 11 [1,6,0,0,10,4,0,2,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step113113 : Forces 13 101 11 [1,6,0,0,0,4,10,2,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step113114 : Forces 13 101 11 [1,6,0,0,0,4,0,2,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60521 : Forces 13 101 10 [1,6,0,0,0,4,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step113109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113110⟩, step113111⟩, step113112⟩, True.intro⟩, step113113⟩, True.intro⟩, step113114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28246 : Forces 13 101 9 [1,6,0,0,0,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60516⟩, step60517⟩, step60518⟩, True.intro⟩, step60519⟩, True.intro⟩, step60520⟩, step60521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12919 : Forces 13 101 8 [1,6,0,0,0,4,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28246
  decide +kernel

theorem step5943 : Forces 13 101 7 [1,6,0,0,0,4,0,2,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12919
  decide +kernel

theorem step12920 : Forces 13 101 8 [1,0,6,0,0,4,0,2,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step12921 : Forces 13 101 8 [1,7,6,0,0,4,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12922 : Forces 13 101 8 [1,0,6,7,0,4,0,2,0,0,5,3] [] Required := by
  refine priced 10003 [(63,p 0x32c98941728e62241481ca31a3082),(64,p 0x32c98941324e622414818a31a3082),(664,p 0x32c98941324e622314818a3122082),(317,p 0x32a92941120e61a314818a3122082),(474,p 0x65325282241cc18a5122082)] ?_
  decide +kernel

theorem step60522 : Forces 13 101 10 [1,0,6,0,7,4,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step268612 : Forces 13 101 13 [1,9,6,0,7,4,0,2,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step268613 : Forces 13 101 13 [1,9,6,12,7,4,0,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268614 : Forces 13 101 13 [1,9,6,0,7,4,12,2,0,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step268615 : Forces 13 101 13 [1,9,6,0,7,4,0,2,12,0,5,3] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939478c41862083102),(271,p 0xc98a48c520992730939468c41852082902),(270,p 0xc98a48c520992730939468a41842082102),(270,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step358058 : Forces 13 101 14 [1,9,6,0,7,4,0,2,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358059 : Forces 13 101 14 [1,9,6,13,7,4,0,2,0,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step358060 : Forces 13 101 14 [1,9,6,0,7,4,13,2,0,12,5,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step358061 : Forces 13 101 14 [1,9,6,0,7,4,0,2,13,12,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268616 : Forces 13 101 13 [1,9,6,0,7,4,0,2,0,12,5,3] [] Required := by
  refine splitGap ?_ step358058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358059⟩, True.intro⟩, True.intro⟩, step358060⟩, True.intro⟩, step358061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180766 : Forces 13 101 12 [1,9,6,0,7,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step268612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268613⟩, True.intro⟩, True.intro⟩, step268614⟩, True.intro⟩, step268615⟩, step268616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113115 : Forces 13 101 11 [1,9,6,0,7,4,0,2,0,0,5,3] [] Required := by
  refine advance 4 6 ?_ step180766
  decide +kernel

theorem step60523 : Forces 13 101 10 [1,9,6,0,7,4,0,2,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step113115
  decide +kernel

theorem step60524 : Forces 13 101 10 [1,0,6,9,7,4,0,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60525 : Forces 13 101 10 [1,0,6,0,7,4,9,2,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60526 : Forces 13 101 10 [1,0,6,0,7,4,0,2,9,0,5,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step60527 : Forces 13 101 10 [1,0,6,0,7,4,0,2,0,9,5,3] [] Required := by
  refine priced 10000 [(909,p 0xc98941320e610728d1883122082),(909,p 0x4c94a0890730b10830e1882),(455,p 0xa1082)] ?_
  decide +kernel

theorem step28247 : Forces 13 101 9 [1,0,6,0,7,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60523⟩, True.intro⟩, step60524⟩, True.intro⟩, True.intro⟩, step60525⟩, True.intro⟩, step60526⟩, step60527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12923 : Forces 13 101 8 [1,0,6,0,7,4,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28247
  decide +kernel

theorem step12924 : Forces 13 101 8 [1,0,6,0,0,4,7,2,0,0,5,3] [] Required := by
  refine priced 10007 [(426,p 0x32c98940c49c624c4d120831a3082),(106,p 0x32992940949c4a4c34b1083122082),(213,p 0xca64a5034b1083122082),(177,p 0xca64a5034b10830e1882),(284,p 0x32992940d14840e1882),(390,p 0x32992940b10840e1882),(35,p 0x2a992940b10840e1882),(71,p 0xaa64a5010840e1882)] ?_
  decide +kernel

theorem step12925 : Forces 13 101 8 [1,0,6,0,0,4,0,2,7,0,5,3] [] Required := by
  refine priced 9999 [(270,p 0x32629231482a49cc4d11c831a3082),(811,p 0x32629231482649cc44d1483122082),(270,p 0x10840a1082),(946,p 0xa1082)] ?_
  decide +kernel

theorem step12926 : Forces 13 101 8 [1,0,6,0,0,4,0,2,0,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x1325282241cc34910830e1882)] ?_
  decide +kernel

theorem step5944 : Forces 13 101 7 [1,0,6,0,0,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step12920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12921⟩, True.intro⟩, step12922⟩, step12923⟩, True.intro⟩, step12924⟩, True.intro⟩, step12925⟩, step12926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12927 : Forces 13 101 8 [1,0,0,6,0,4,0,2,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12928 : Forces 13 101 8 [1,7,0,6,0,4,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12929 : Forces 13 101 8 [1,0,7,6,0,4,0,2,0,0,5,3] [] Required := by
  refine priced 10002 [(112,p 0x32c98941728e62241481ca31a3082),(113,p 0x32c98941324e622314818a31a3082),(505,p 0x32c98941324e622314818a3122082),(113,p 0x32c98941320e622314818a3122082),(674,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step12930 : Forces 13 101 8 [1,0,0,6,7,4,0,2,0,0,5,3] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step12931 : Forces 13 101 8 [1,0,0,6,0,4,7,2,0,0,5,3] [] Required := by
  refine priced 10000 [(500,p 0x32c98940c49c624c4c829089a3082),(667,p 0xca64a502c529048e1882),(166,p 0xc92948529448a1082)] ?_
  decide +kernel

theorem step12932 : Forces 13 101 8 [1,0,0,6,0,4,0,2,7,0,5,3] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4c829079a3082),(371,p 0x32629231482649cc3c62906922082),(370,p 0x32629229482649cc3462904922082),(926,p 0xa1082)] ?_
  decide +kernel

theorem step60528 : Forces 13 101 10 [1,0,0,6,0,4,0,2,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step180767 : Forces 13 101 12 [1,9,0,6,0,4,0,2,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180768 : Forces 13 101 12 [1,9,11,6,0,4,0,2,0,7,5,3] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step180769 : Forces 13 101 12 [1,9,0,6,11,4,0,2,0,7,5,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step180770 : Forces 13 101 12 [1,9,0,6,0,4,11,2,0,7,5,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step180771 : Forces 13 101 12 [1,9,0,6,0,4,0,2,11,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113116 : Forces 13 101 11 [1,9,0,6,0,4,0,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step180767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180768⟩, True.intro⟩, step180769⟩, True.intro⟩, step180770⟩, True.intro⟩, step180771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60529 : Forces 13 101 10 [1,9,0,6,0,4,0,2,0,7,5,3] [] Required := by
  refine advance 0 2 ?_ step113116
  decide +kernel

theorem step60530 : Forces 13 101 10 [1,0,9,6,0,4,0,2,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step60531 : Forces 13 101 10 [1,0,0,6,9,4,0,2,0,7,5,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step60532 : Forces 13 101 10 [1,0,0,6,0,4,9,2,0,7,5,3] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step60533 : Forces 13 101 10 [1,0,0,6,0,4,0,2,9,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step28248 : Forces 13 101 9 [1,0,0,6,0,4,0,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step60528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60529⟩, step60530⟩, True.intro⟩, step60531⟩, True.intro⟩, step60532⟩, True.intro⟩, step60533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12933 : Forces 13 101 8 [1,0,0,6,0,4,0,2,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step28248
  decide +kernel

theorem step5945 : Forces 13 101 7 [1,0,0,6,0,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step12927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12928⟩, step12929⟩, True.intro⟩, step12930⟩, True.intro⟩, step12931⟩, True.intro⟩, step12932⟩, step12933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12934 : Forces 13 101 8 [1,0,0,0,6,4,0,2,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step12935 : Forces 13 101 8 [1,7,0,0,6,4,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step60534 : Forces 13 101 10 [1,0,7,0,6,4,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step60535 : Forces 13 101 10 [1,9,7,0,6,4,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step60536 : Forces 13 101 10 [1,0,7,9,6,4,0,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60537 : Forces 13 101 10 [1,0,7,0,6,4,9,2,0,0,5,3] [] Required := by
  refine priced 10000 [(313,p 0x1964c4a0624e312612929120831e3882),(138,p 0xcb2625031271693111c83162882),(487,p 0x653252812938910830e1882),(312,p 0xc92948910830e1882),(486,p 0xb92948910830e1882)] ?_
  decide +kernel

theorem step60538 : Forces 13 101 10 [1,0,7,0,6,4,0,2,9,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step60539 : Forces 13 101 10 [1,0,7,0,6,4,0,2,0,9,5,3] [] Required := by
  refine priced 10000 [(244,p 0xc98941324e610728d1883162882),(244,p 0xc98941324e610728d1883122082),(244,p 0xc98941320e610728d1883122082),(731,p 0xa94941120e610728d14830e1882),(1098,p 0xa1082)] ?_
  decide +kernel

theorem step28249 : Forces 13 101 9 [1,0,7,0,6,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60535⟩, True.intro⟩, step60536⟩, True.intro⟩, True.intro⟩, step60537⟩, True.intro⟩, step60538⟩, step60539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12936 : Forces 13 101 8 [1,0,7,0,6,4,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28249
  decide +kernel

theorem step12937 : Forces 13 101 8 [1,0,0,7,6,4,0,2,0,0,5,3] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step12938 : Forces 13 101 8 [1,0,0,0,6,4,7,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step12939 : Forces 13 101 8 [1,0,0,0,6,4,0,2,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a49cc24e51a6962882)] ?_
  decide +kernel

theorem step12940 : Forces 13 101 8 [1,0,0,0,6,4,0,2,0,7,5,3] [] Required := by
  refine priced 10002 [(667,p 0x1931282a49cc20e5226962882),(222,p 0x1931282241cc20e51a58e1882),(222,p 0x1529282241cc20e51a48e1882),(1333,p 0x38a1082),(112,p 0xa1082)] ?_
  decide +kernel

theorem step5946 : Forces 13 101 7 [1,0,0,0,6,4,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step12934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12935⟩, step12936⟩, step12937⟩, True.intro⟩, True.intro⟩, step12938⟩, True.intro⟩, step12939⟩, step12940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5947 : Forces 13 101 7 [1,0,0,0,0,4,6,2,0,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step5948 : Forces 13 101 7 [1,0,0,0,0,4,0,2,6,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

end Pure13L101
