import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43060 : Forces 13 101 9 [1,0,6,0,0,7,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step152293 : Forces 13 101 11 [1,8,6,0,0,7,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step232859 : Forces 13 101 12 [1,8,6,10,0,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step327655 : Forces 13 101 13 [1,8,6,10,11,7,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327656 : Forces 13 101 13 [1,8,6,10,11,7,12,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step327657 : Forces 13 101 13 [1,8,6,10,11,7,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step327658 : Forces 13 101 13 [1,8,6,10,11,7,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232860 : Forces 13 101 12 [1,8,6,10,11,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327656⟩, True.intro⟩, step327657⟩, step327658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232861 : Forces 13 101 12 [1,8,6,10,0,7,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232862 : Forces 13 101 12 [1,8,6,10,0,7,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232863 : Forces 13 101 12 [1,8,6,10,0,7,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152294 : Forces 13 101 11 [1,8,6,10,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232860⟩, True.intro⟩, step232861⟩, True.intro⟩, step232862⟩, step232863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232864 : Forces 13 101 12 [1,8,6,0,10,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step232865 : Forces 13 101 12 [1,8,6,11,10,7,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step232866 : Forces 13 101 12 [1,8,6,0,10,7,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232867 : Forces 13 101 12 [1,8,6,0,10,7,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232868 : Forces 13 101 12 [1,8,6,0,10,7,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152295 : Forces 13 101 11 [1,8,6,0,10,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232865⟩, True.intro⟩, True.intro⟩, step232866⟩, True.intro⟩, step232867⟩, step232868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152296 : Forces 13 101 11 [1,8,6,0,0,7,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step152297 : Forces 13 101 11 [1,8,6,0,0,7,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152298 : Forces 13 101 11 [1,8,6,0,0,7,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89484 : Forces 13 101 10 [1,8,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152294⟩, step152295⟩, True.intro⟩, step152296⟩, True.intro⟩, step152297⟩, step152298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43061 : Forces 13 101 9 [1,8,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89484
  decide +kernel

theorem step89485 : Forces 13 101 10 [1,0,6,8,0,7,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step232869 : Forces 13 101 12 [1,9,6,8,0,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step232870 : Forces 13 101 12 [1,9,6,8,11,7,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step232871 : Forces 13 101 12 [1,9,6,8,0,7,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232872 : Forces 13 101 12 [1,9,6,8,0,7,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232873 : Forces 13 101 12 [1,9,6,8,0,7,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152299 : Forces 13 101 11 [1,9,6,8,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232870⟩, True.intro⟩, step232871⟩, True.intro⟩, step232872⟩, step232873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89486 : Forces 13 101 10 [1,9,6,8,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152299
  decide +kernel

theorem step89487 : Forces 13 101 10 [1,0,6,8,9,7,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step152300 : Forces 13 101 11 [1,0,6,8,0,7,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152301 : Forces 13 101 11 [1,10,6,8,0,7,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step152302 : Forces 13 101 11 [1,0,6,8,10,7,9,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step152303 : Forces 13 101 11 [1,0,6,8,0,7,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step152304 : Forces 13 101 11 [1,0,6,8,0,7,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89488 : Forces 13 101 10 [1,0,6,8,0,7,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152301⟩, True.intro⟩, True.intro⟩, step152302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152303⟩, step152304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152305 : Forces 13 101 11 [1,0,6,8,0,7,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step327659 : Forces 13 101 13 [1,10,6,8,0,7,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327660 : Forces 13 101 13 [1,10,6,8,12,7,0,4,9,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c520992730939439c8),(3,p 0x64c5245a904c939839ca)] ?_
  decide +kernel

theorem step327661 : Forces 13 101 13 [1,10,6,8,0,7,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step327662 : Forces 13 101 13 [1,10,6,8,0,7,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232874 : Forces 13 101 12 [1,10,6,8,0,7,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327660⟩, True.intro⟩, step327661⟩, True.intro⟩, True.intro⟩, step327662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152306 : Forces 13 101 11 [1,10,6,8,0,7,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232874
  decide +kernel

theorem step152307 : Forces 13 101 11 [1,0,6,8,10,7,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step152308 : Forces 13 101 11 [1,0,6,8,0,7,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step152309 : Forces 13 101 11 [1,0,6,8,0,7,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89489 : Forces 13 101 10 [1,0,6,8,0,7,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152306⟩, True.intro⟩, True.intro⟩, step152307⟩, True.intro⟩, step152308⟩, True.intro⟩, True.intro⟩, step152309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89490 : Forces 13 101 10 [1,0,6,8,0,7,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43062 : Forces 13 101 9 [1,0,6,8,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89486⟩, True.intro⟩, True.intro⟩, step89487⟩, True.intro⟩, step89488⟩, True.intro⟩, step89489⟩, step89490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89491 : Forces 13 101 10 [1,0,6,0,8,7,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step89492 : Forces 13 101 10 [1,9,6,0,8,7,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89493 : Forces 13 101 10 [1,0,6,9,8,7,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step152310 : Forces 13 101 11 [1,0,6,0,8,7,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step152311 : Forces 13 101 11 [1,10,6,0,8,7,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step152312 : Forces 13 101 11 [1,0,6,10,8,7,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step152313 : Forces 13 101 11 [1,0,6,0,8,7,9,4,10,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step152314 : Forces 13 101 11 [1,0,6,0,8,7,9,4,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89494 : Forces 13 101 10 [1,0,6,0,8,7,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152311⟩, True.intro⟩, step152312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152313⟩, step152314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152315 : Forces 13 101 11 [1,0,6,0,8,7,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step327663 : Forces 13 101 13 [1,10,6,0,8,7,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step327664 : Forces 13 101 13 [1,10,6,12,8,7,0,4,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step327665 : Forces 13 101 13 [1,10,6,0,8,7,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327666 : Forces 13 101 13 [1,10,6,0,8,7,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232875 : Forces 13 101 12 [1,10,6,0,8,7,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327664⟩, True.intro⟩, True.intro⟩, step327665⟩, True.intro⟩, True.intro⟩, step327666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152316 : Forces 13 101 11 [1,10,6,0,8,7,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232875
  decide +kernel

theorem step152317 : Forces 13 101 11 [1,0,6,10,8,7,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step152318 : Forces 13 101 11 [1,0,6,0,8,7,10,4,9,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x326292314814a38f1883162882),(938,p 0x19314918a40d1883122082),(781,p 0x10840e1882)] ?_
  decide +kernel

theorem step152319 : Forces 13 101 11 [1,0,6,0,8,7,0,4,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89495 : Forces 13 101 10 [1,0,6,0,8,7,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152316⟩, True.intro⟩, step152317⟩, True.intro⟩, True.intro⟩, step152318⟩, True.intro⟩, True.intro⟩, step152319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152320 : Forces 13 101 11 [1,0,6,0,8,7,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step393673 : Forces 13 101 14 [1,10,6,0,8,7,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step393674 : Forces 13 101 14 [1,10,6,13,8,7,0,4,0,9,3,2] [] Required := by
  refine priced 10000 [(769,p 0x3262504c839841ca),(1539,p 0x1325282239cc)] ?_
  decide +kernel

theorem step393675 : Forces 13 101 14 [1,10,6,0,8,7,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393676 : Forces 13 101 14 [1,10,6,0,8,7,0,4,13,9,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step327667 : Forces 13 101 13 [1,10,6,0,8,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393674⟩, True.intro⟩, True.intro⟩, step393675⟩, True.intro⟩, step393676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232876 : Forces 13 101 12 [1,10,6,0,8,7,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327667
  decide +kernel

theorem step152321 : Forces 13 101 11 [1,10,6,0,8,7,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step232876
  decide +kernel

theorem step152322 : Forces 13 101 11 [1,0,6,10,8,7,0,4,0,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step152323 : Forces 13 101 11 [1,0,6,0,8,7,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152324 : Forces 13 101 11 [1,0,6,0,8,7,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89496 : Forces 13 101 10 [1,0,6,0,8,7,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152321⟩, True.intro⟩, step152322⟩, True.intro⟩, True.intro⟩, step152323⟩, True.intro⟩, step152324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43063 : Forces 13 101 9 [1,0,6,0,8,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89492⟩, True.intro⟩, step89493⟩, True.intro⟩, True.intro⟩, step89494⟩, True.intro⟩, step89495⟩, step89496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89497 : Forces 13 101 10 [1,0,6,0,0,7,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step89498 : Forces 13 101 10 [1,9,6,0,0,7,8,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step89499 : Forces 13 101 10 [1,0,6,9,0,7,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step89500 : Forces 13 101 10 [1,0,6,0,9,7,8,4,0,0,3,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e2d2612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step89501 : Forces 13 101 10 [1,0,6,0,0,7,8,4,9,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x19314918a40c51c5a8c4d11c83162882),(833,p 0x5a9434910830e1882),(555,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step89502 : Forces 13 101 10 [1,0,6,0,0,7,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43064 : Forces 13 101 9 [1,0,6,0,0,7,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89498⟩, True.intro⟩, step89499⟩, step89500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89501⟩, step89502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89503 : Forces 13 101 10 [1,0,6,0,0,7,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step232877 : Forces 13 101 12 [1,9,6,0,0,7,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step393677 : Forces 13 101 14 [1,9,6,11,0,7,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427914 : Forces 13 101 15 [1,9,6,11,13,7,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427915 : Forces 13 101 15 [1,9,6,11,13,7,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step427916 : Forces 13 101 15 [1,9,6,11,13,7,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step393678 : Forces 13 101 14 [1,9,6,11,13,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427915⟩, True.intro⟩, True.intro⟩, step427916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393679 : Forces 13 101 14 [1,9,6,11,0,7,13,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step393680 : Forces 13 101 14 [1,9,6,11,0,7,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327668 : Forces 13 101 13 [1,9,6,11,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393678⟩, True.intro⟩, step393679⟩, True.intro⟩, True.intro⟩, step393680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232878 : Forces 13 101 12 [1,9,6,11,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327668
  decide +kernel

theorem step393681 : Forces 13 101 14 [1,9,6,0,11,7,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427917 : Forces 13 101 15 [1,9,6,13,11,7,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427918 : Forces 13 101 15 [1,9,6,13,11,7,14,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step427919 : Forces 13 101 15 [1,9,6,13,11,7,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393682 : Forces 13 101 14 [1,9,6,13,11,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427918⟩, True.intro⟩, True.intro⟩, step427919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427920 : Forces 13 101 15 [1,9,6,0,11,7,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427921 : Forces 13 101 15 [1,9,6,14,11,7,13,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step427922 : Forces 13 101 15 [1,9,6,0,11,7,13,4,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393683 : Forces 13 101 14 [1,9,6,0,11,7,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393684 : Forces 13 101 14 [1,9,6,0,11,7,0,4,8,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step327669 : Forces 13 101 13 [1,9,6,0,11,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393682⟩, True.intro⟩, True.intro⟩, step393683⟩, True.intro⟩, True.intro⟩, step393684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232879 : Forces 13 101 12 [1,9,6,0,11,7,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327669
  decide +kernel

theorem step232880 : Forces 13 101 12 [1,9,6,0,0,7,11,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232881 : Forces 13 101 12 [1,9,6,0,0,7,0,4,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152325 : Forces 13 101 11 [1,9,6,0,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232878⟩, step232879⟩, True.intro⟩, step232880⟩, True.intro⟩, True.intro⟩, step232881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89504 : Forces 13 101 10 [1,9,6,0,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152325
  decide +kernel

theorem step152326 : Forces 13 101 11 [1,0,6,9,0,7,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step393685 : Forces 13 101 14 [1,10,6,9,0,7,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393686 : Forces 13 101 14 [1,10,6,9,13,7,0,4,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step393687 : Forces 13 101 14 [1,10,6,9,0,7,13,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393688 : Forces 13 101 14 [1,10,6,9,0,7,0,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327670 : Forces 13 101 13 [1,10,6,9,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393686⟩, True.intro⟩, step393687⟩, True.intro⟩, True.intro⟩, step393688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232882 : Forces 13 101 12 [1,10,6,9,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327670
  decide +kernel

theorem step152327 : Forces 13 101 11 [1,10,6,9,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232882
  decide +kernel

theorem step152328 : Forces 13 101 11 [1,0,6,9,10,7,0,4,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step152329 : Forces 13 101 11 [1,0,6,9,0,7,10,4,8,0,3,2] [] Required := by
  refine priced 3334 [(20,p 0xc98a48c520628e314626494820a31a3082),(337,p 0x326292314822314818a3122082),(278,p 0x14a50e1882)] ?_
  decide +kernel

theorem step152330 : Forces 13 101 11 [1,0,6,9,0,7,0,4,8,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89505 : Forces 13 101 10 [1,0,6,9,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152327⟩, True.intro⟩, True.intro⟩, step152328⟩, True.intro⟩, step152329⟩, True.intro⟩, True.intro⟩, step152330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152331 : Forces 13 101 11 [1,0,6,0,9,7,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step152332 : Forces 13 101 11 [1,10,6,0,9,7,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step152333 : Forces 13 101 11 [1,0,6,10,9,7,0,4,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152334 : Forces 13 101 11 [1,0,6,0,9,7,10,4,8,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x326292314814a38f1883162882),(938,p 0x19314918a40d1883122082),(781,p 0x10840e1882)] ?_
  decide +kernel

theorem step152335 : Forces 13 101 11 [1,0,6,0,9,7,0,4,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step89506 : Forces 13 101 10 [1,0,6,0,9,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152332⟩, True.intro⟩, step152333⟩, True.intro⟩, True.intro⟩, step152334⟩, True.intro⟩, True.intro⟩, step152335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89507 : Forces 13 101 10 [1,0,6,0,0,7,9,4,8,0,3,2] [] Required := by
  refine priced 10006 [(179,p 0x19314918a40c51c628c4d320831a3082),(714,p 0x64c524629044d1483122082),(893,p 0x529434910830e1882),(178,p 0x10840a1082)] ?_
  decide +kernel

theorem step89508 : Forces 13 101 10 [1,0,6,0,0,7,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43065 : Forces 13 101 9 [1,0,6,0,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89504⟩, True.intro⟩, step89505⟩, step89506⟩, True.intro⟩, step89507⟩, True.intro⟩, True.intro⟩, step89508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89509 : Forces 13 101 10 [1,0,6,0,0,7,0,4,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step89510 : Forces 13 101 10 [1,9,6,0,0,7,0,4,0,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x264a504473986922106),(1,p 0x992940739c6922106)] ?_
  decide +kernel

theorem step152336 : Forces 13 101 11 [1,0,6,9,0,7,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step152337 : Forces 13 101 11 [1,10,6,9,0,7,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152338 : Forces 13 101 11 [1,0,6,9,10,7,0,4,0,8,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step327671 : Forces 13 101 13 [1,0,6,9,0,7,10,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step327672 : Forces 13 101 13 [1,12,6,9,0,7,10,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step327673 : Forces 13 101 13 [1,0,6,9,12,7,10,4,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step327674 : Forces 13 101 13 [1,0,6,9,0,7,10,4,12,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step232883 : Forces 13 101 12 [1,0,6,9,0,7,10,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step327672⟩, True.intro⟩, True.intro⟩, step327673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152339 : Forces 13 101 11 [1,0,6,9,0,7,10,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232883
  decide +kernel

theorem step152340 : Forces 13 101 11 [1,0,6,9,0,7,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step89511 : Forces 13 101 10 [1,0,6,9,0,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152337⟩, True.intro⟩, True.intro⟩, step152338⟩, True.intro⟩, step152339⟩, True.intro⟩, step152340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152341 : Forces 13 101 11 [1,0,6,0,9,7,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step152342 : Forces 13 101 11 [1,10,6,0,9,7,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152343 : Forces 13 101 11 [1,0,6,10,9,7,0,4,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step327675 : Forces 13 101 13 [1,0,6,0,9,7,10,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step327676 : Forces 13 101 13 [1,12,6,0,9,7,10,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step327677 : Forces 13 101 13 [1,0,6,12,9,7,10,4,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step327678 : Forces 13 101 13 [1,0,6,0,9,7,10,4,12,8,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step232884 : Forces 13 101 12 [1,0,6,0,9,7,10,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step327676⟩, True.intro⟩, step327677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152344 : Forces 13 101 11 [1,0,6,0,9,7,10,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232884
  decide +kernel

theorem step152345 : Forces 13 101 11 [1,0,6,0,9,7,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step89512 : Forces 13 101 10 [1,0,6,0,9,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152342⟩, True.intro⟩, step152343⟩, True.intro⟩, True.intro⟩, step152344⟩, True.intro⟩, step152345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89513 : Forces 13 101 10 [1,0,6,0,0,7,9,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89514 : Forces 13 101 10 [1,0,6,0,0,7,0,4,9,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step43066 : Forces 13 101 9 [1,0,6,0,0,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step89509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89510⟩, True.intro⟩, step89511⟩, step89512⟩, True.intro⟩, step89513⟩, True.intro⟩, step89514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19306 : Forces 13 101 8 [1,0,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43061⟩, True.intro⟩, step43062⟩, step43063⟩, True.intro⟩, step43064⟩, True.intro⟩, step43065⟩, step43066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43067 : Forces 13 101 9 [1,0,6,0,0,0,7,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step152346 : Forces 13 101 11 [1,8,6,0,0,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step152347 : Forces 13 101 11 [1,8,6,10,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step327679 : Forces 13 101 13 [1,8,6,0,10,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step393689 : Forces 13 101 14 [1,8,6,12,10,0,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393690 : Forces 13 101 14 [1,8,6,12,10,13,7,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a04a4e)] ?_
  decide +kernel

theorem step393691 : Forces 13 101 14 [1,8,6,12,10,0,7,4,13,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step393692 : Forces 13 101 14 [1,8,6,12,10,0,7,4,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327680 : Forces 13 101 13 [1,8,6,12,10,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393690⟩, True.intro⟩, True.intro⟩, step393691⟩, step393692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393693 : Forces 13 101 14 [1,8,6,0,10,12,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step393694 : Forces 13 101 14 [1,8,6,13,10,12,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step448788 : Forces 13 101 17 [1,8,6,0,10,12,7,4,13,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448789 : Forces 13 101 17 [1,8,6,16,10,12,7,4,13,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step448790 : Forces 13 101 17 [1,8,6,0,10,12,7,4,13,16,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step442858 : Forces 13 101 16 [1,8,6,0,10,12,7,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step448788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427923 : Forces 13 101 15 [1,8,6,0,10,12,7,4,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442858
  decide +kernel

theorem step393695 : Forces 13 101 14 [1,8,6,0,10,12,7,4,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427923
  decide +kernel

theorem step393696 : Forces 13 101 14 [1,8,6,0,10,12,7,4,0,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step327681 : Forces 13 101 13 [1,8,6,0,10,12,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393695⟩, step393696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327682 : Forces 13 101 13 [1,8,6,0,10,0,7,4,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step327683 : Forces 13 101 13 [1,8,6,0,10,0,7,4,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232885 : Forces 13 101 12 [1,8,6,0,10,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327680⟩, True.intro⟩, step327681⟩, True.intro⟩, True.intro⟩, step327682⟩, step327683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152348 : Forces 13 101 11 [1,8,6,0,10,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step232885
  decide +kernel

theorem step152349 : Forces 13 101 11 [1,8,6,0,0,10,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a45922106),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step152350 : Forces 13 101 11 [1,8,6,0,0,0,7,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152351 : Forces 13 101 11 [1,8,6,0,0,0,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89515 : Forces 13 101 10 [1,8,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152347⟩, step152348⟩, step152349⟩, True.intro⟩, True.intro⟩, step152350⟩, step152351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43068 : Forces 13 101 9 [1,8,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89515
  decide +kernel

theorem step89516 : Forces 13 101 10 [1,0,6,8,0,0,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89517 : Forces 13 101 10 [1,9,6,8,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a079a2948),(1,p 0x55325281a294a)] ?_
  decide +kernel

theorem step152352 : Forces 13 101 11 [1,0,6,8,9,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152353 : Forces 13 101 11 [1,10,6,8,9,0,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152354 : Forces 13 101 11 [1,0,6,8,9,10,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152355 : Forces 13 101 11 [1,0,6,8,9,0,7,4,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step152356 : Forces 13 101 11 [1,0,6,8,9,0,7,4,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c8314418820c3162882),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step89518 : Forces 13 101 10 [1,0,6,8,9,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152354⟩, True.intro⟩, True.intro⟩, step152355⟩, step152356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152357 : Forces 13 101 11 [1,0,6,8,0,9,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152358 : Forces 13 101 11 [1,10,6,8,0,9,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152359 : Forces 13 101 11 [1,0,6,8,10,9,7,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step152360 : Forces 13 101 11 [1,0,6,8,0,9,7,4,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step152361 : Forces 13 101 11 [1,0,6,8,0,9,7,4,0,10,3,2] [] Required := by
  refine priced 9998 [(526,p 0x64c4a0624e29262241481ca3162882),(263,p 0x12948b14a40a1082),(2369,p 0x4a5214a50a1082),(263,p 0x14a50a1082)] ?_
  decide +kernel

theorem step89519 : Forces 13 101 10 [1,0,6,8,0,9,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152358⟩, True.intro⟩, True.intro⟩, step152359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152360⟩, step152361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89520 : Forces 13 101 10 [1,0,6,8,0,0,7,4,9,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a2394818a3162882),(834,p 0xd14a50a1082),(833,p 0x18c60a1082)] ?_
  decide +kernel

theorem step89521 : Forces 13 101 10 [1,0,6,8,0,0,7,4,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43069 : Forces 13 101 9 [1,0,6,8,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89517⟩, True.intro⟩, True.intro⟩, step89518⟩, step89519⟩, True.intro⟩, True.intro⟩, step89520⟩, step89521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89522 : Forces 13 101 10 [1,0,6,0,8,0,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step327684 : Forces 13 101 13 [1,9,6,0,8,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step393697 : Forces 13 101 14 [1,9,6,12,8,0,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393698 : Forces 13 101 14 [1,9,6,12,8,13,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step427924 : Forces 13 101 15 [1,9,6,12,8,0,7,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427925 : Forces 13 101 15 [1,9,6,12,8,14,7,4,13,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6294)] ?_
  decide +kernel

theorem step427926 : Forces 13 101 15 [1,9,6,12,8,0,7,4,13,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step393699 : Forces 13 101 14 [1,9,6,12,8,0,7,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393700 : Forces 13 101 14 [1,9,6,12,8,0,7,4,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327685 : Forces 13 101 13 [1,9,6,12,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393698⟩, True.intro⟩, True.intro⟩, step393699⟩, step393700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393701 : Forces 13 101 14 [1,9,6,0,8,12,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step393702 : Forces 13 101 14 [1,9,6,13,8,12,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step427927 : Forces 13 101 15 [1,9,6,0,8,12,7,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427928 : Forces 13 101 15 [1,9,6,14,8,12,7,4,13,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step427929 : Forces 13 101 15 [1,9,6,0,8,12,7,4,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393703 : Forces 13 101 14 [1,9,6,0,8,12,7,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393704 : Forces 13 101 14 [1,9,6,0,8,12,7,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327686 : Forces 13 101 13 [1,9,6,0,8,12,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393703⟩, step393704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327687 : Forces 13 101 13 [1,9,6,0,8,0,7,4,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step327688 : Forces 13 101 13 [1,9,6,0,8,0,7,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232886 : Forces 13 101 12 [1,9,6,0,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327685⟩, True.intro⟩, step327686⟩, True.intro⟩, True.intro⟩, step327687⟩, step327688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152362 : Forces 13 101 11 [1,9,6,0,8,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step232886
  decide +kernel

theorem step89523 : Forces 13 101 10 [1,9,6,0,8,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152362
  decide +kernel

theorem step152363 : Forces 13 101 11 [1,0,6,9,8,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152364 : Forces 13 101 11 [1,10,6,9,8,0,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152365 : Forces 13 101 11 [1,0,6,9,8,10,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152366 : Forces 13 101 11 [1,0,6,9,8,0,7,4,10,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step152367 : Forces 13 101 11 [1,0,6,9,8,0,7,4,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89524 : Forces 13 101 10 [1,0,6,9,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152365⟩, True.intro⟩, True.intro⟩, step152366⟩, step152367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89525 : Forces 13 101 10 [1,0,6,0,8,9,7,4,0,0,3,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e2d2612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step89526 : Forces 13 101 10 [1,0,6,0,8,0,7,4,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step152368 : Forces 13 101 11 [1,0,6,0,8,0,7,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step152369 : Forces 13 101 11 [1,10,6,0,8,0,7,4,0,9,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152370 : Forces 13 101 11 [1,0,6,10,8,0,7,4,0,9,3,2] [] Required := by
  refine priced 5000 [(326,p 0x64c4a0624e4c831441881cc3162882),(163,p 0x992941118c50e1882),(435,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step152371 : Forces 13 101 11 [1,0,6,0,8,10,7,4,0,9,3,2] [] Required := by
  refine priced 10003 [(313,p 0x64c4a0624e29261292911c83162882),(312,p 0x19292812938b14830e1882),(1562,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step152372 : Forces 13 101 11 [1,0,6,0,8,0,7,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89527 : Forces 13 101 10 [1,0,6,0,8,0,7,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152369⟩, True.intro⟩, step152370⟩, True.intro⟩, step152371⟩, True.intro⟩, True.intro⟩, step152372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43070 : Forces 13 101 9 [1,0,6,0,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89523⟩, True.intro⟩, step89524⟩, True.intro⟩, step89525⟩, True.intro⟩, True.intro⟩, step89526⟩, step89527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89528 : Forces 13 101 10 [1,0,6,0,0,8,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step89529 : Forces 13 101 10 [1,9,6,0,0,8,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step89530 : Forces 13 101 10 [1,0,6,9,0,8,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step89531 : Forces 13 101 10 [1,0,6,0,9,8,7,4,0,0,3,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e2d2612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step89532 : Forces 13 101 10 [1,0,6,0,0,8,7,4,9,0,3,2] [] Required := by
  refine priced 10006 [(179,p 0x19314918a40c51c628c4d320831a3082),(714,p 0x64c524629044d1483122082),(893,p 0x529434910830e1882),(178,p 0x10840a1082)] ?_
  decide +kernel

theorem step89533 : Forces 13 101 10 [1,0,6,0,0,8,7,4,0,9,3,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940a49c4a4c44f1883122082),(432,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step43071 : Forces 13 101 9 [1,0,6,0,0,8,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89529⟩, True.intro⟩, step89530⟩, step89531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89532⟩, step89533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43072 : Forces 13 101 9 [1,0,6,0,0,0,7,4,8,0,3,2] [] Required := by
  refine priced 10004 [(695,p 0x326292314818a3934cf1883162882),(33,p 0x326292314818a39344f1483162882),(34,p 0x326292314816a39344d1483122082),(894,p 0x14a50f2c910830e1882),(198,p 0x14a50a1082)] ?_
  decide +kernel

theorem step43073 : Forces 13 101 9 [1,0,6,0,0,0,7,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step19307 : Forces 13 101 8 [1,0,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43068⟩, True.intro⟩, step43069⟩, step43070⟩, step43071⟩, True.intro⟩, True.intro⟩, step43072⟩, step43073⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
