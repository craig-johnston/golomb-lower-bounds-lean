import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40831 : Forces 13 101 9 [1,4,0,0,0,6,0,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40832 : Forces 13 101 9 [1,4,8,0,0,6,0,0,0,3,7,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step40833 : Forces 13 101 9 [1,4,0,8,0,6,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step40834 : Forces 13 101 9 [1,4,0,0,8,6,0,0,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0xaa278e730b1c318818c2),(1,p 0x5511ce71218c6),(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step40835 : Forces 13 101 9 [1,4,0,0,0,6,8,0,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0xaa2420e34b1c318818c2),(1,p 0x2a42102c91c318818c2),(3,p 0x54842059218c6),(1,p 0x842059218c6),(2,p 0x2108162108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step224716 : Forces 13 101 12 [1,4,0,0,0,6,0,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step224717 : Forces 13 101 12 [1,4,11,0,0,6,0,8,0,3,7,2] [] Required := by
  refine priced 10000 [(769,p 0xc98941120e61a68841842082102),(769,p 0xa9294111ce61a2108),(770,p 0x52521ce71a2108),(3846,p 0x1ce7162108)] ?_
  decide +kernel

theorem step387115 : Forces 13 101 14 [1,4,0,11,0,6,0,8,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step387116 : Forces 13 101 14 [1,4,13,11,0,6,0,8,0,3,7,2] [] Required := by
  refine priced 6 [(1,p 0xc94941120e61a3148)] ?_
  decide +kernel

theorem step423843 : Forces 13 101 15 [1,4,0,11,13,6,0,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423844 : Forces 13 101 15 [1,4,14,11,13,6,0,8,0,3,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step441003 : Forces 13 101 16 [1,4,0,11,13,6,14,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441004 : Forces 13 101 16 [1,4,15,11,13,6,14,8,0,3,7,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step441005 : Forces 13 101 16 [1,4,0,11,13,6,14,8,15,3,7,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step423845 : Forces 13 101 15 [1,4,0,11,13,6,14,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step441003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423846 : Forces 13 101 15 [1,4,0,11,13,6,0,8,14,3,7,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step387117 : Forces 13 101 14 [1,4,0,11,13,6,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step423843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423845⟩, True.intro⟩, step423846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423847 : Forces 13 101 15 [1,4,0,11,0,6,13,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423848 : Forces 13 101 15 [1,4,14,11,0,6,13,8,0,3,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step441006 : Forces 13 101 16 [1,4,0,11,14,6,13,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441007 : Forces 13 101 16 [1,4,15,11,14,6,13,8,0,3,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441008 : Forces 13 101 16 [1,4,0,11,14,6,13,8,15,3,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step423849 : Forces 13 101 15 [1,4,0,11,14,6,13,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step441006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423850 : Forces 13 101 15 [1,4,0,11,0,6,13,8,14,3,7,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step387118 : Forces 13 101 14 [1,4,0,11,0,6,13,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step423847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423848⟩, True.intro⟩, step423849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387119 : Forces 13 101 14 [1,4,0,11,0,6,0,8,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318096 : Forces 13 101 13 [1,4,0,11,0,6,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step387115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387116⟩, True.intro⟩, step387117⟩, True.intro⟩, step387118⟩, True.intro⟩, step387119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224718 : Forces 13 101 12 [1,4,0,11,0,6,0,8,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318096
  decide +kernel

theorem step387120 : Forces 13 101 14 [1,4,0,0,11,6,0,8,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step387121 : Forces 13 101 14 [1,4,13,0,11,6,0,8,0,3,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step423851 : Forces 13 101 15 [1,4,0,13,11,6,0,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423852 : Forces 13 101 15 [1,4,14,13,11,6,0,8,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a439ce)] ?_
  decide +kernel

theorem step441009 : Forces 13 101 16 [1,4,0,13,11,6,14,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441010 : Forces 13 101 16 [1,4,15,13,11,6,14,8,0,3,7,2] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step448107 : Forces 13 101 17 [1,4,0,13,11,6,14,8,15,3,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448108 : Forces 13 101 17 [1,4,16,13,11,6,14,8,15,3,7,2] [] Required := by
  refine collision 1 4 7 11 33 ?_
  decide +kernel

theorem step441011 : Forces 13 101 16 [1,4,0,13,11,6,14,8,15,3,7,2] [] Required := by
  refine splitGap ?_ step448107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423853 : Forces 13 101 15 [1,4,0,13,11,6,14,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step441009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423854 : Forces 13 101 15 [1,4,0,13,11,6,0,8,14,3,7,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step387122 : Forces 13 101 14 [1,4,0,13,11,6,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step423851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423853⟩, True.intro⟩, step423854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387123 : Forces 13 101 14 [1,4,0,0,11,6,13,8,0,3,7,2] [] Required := by
  refine priced 3 [(1,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step387124 : Forces 13 101 14 [1,4,0,0,11,6,0,8,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step318097 : Forces 13 101 13 [1,4,0,0,11,6,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step387120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387121⟩, step387122⟩, True.intro⟩, True.intro⟩, step387123⟩, True.intro⟩, step387124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224719 : Forces 13 101 12 [1,4,0,0,11,6,0,8,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318097
  decide +kernel

theorem step224720 : Forces 13 101 12 [1,4,0,0,0,6,11,8,0,3,7,2] [] Required := by
  refine priced 9999 [(833,p 0x32525034b1c318818c2),(2500,p 0x52523491c318818c2),(2500,p 0x162108)] ?_
  decide +kernel

theorem step224721 : Forces 13 101 12 [1,4,0,0,0,6,0,8,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step146025 : Forces 13 101 11 [1,4,0,0,0,6,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step224716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224717⟩, step224718⟩, step224719⟩, True.intro⟩, step224720⟩, True.intro⟩, step224721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84857 : Forces 13 101 10 [1,4,0,0,0,6,0,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146025
  decide +kernel

theorem step40836 : Forces 13 101 9 [1,4,0,0,0,6,0,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step84857
  decide +kernel

theorem step40837 : Forces 13 101 9 [1,4,0,0,0,6,0,0,8,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step18393 : Forces 13 101 8 [1,4,0,0,0,6,0,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step40831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40832⟩, step40833⟩, step40834⟩, True.intro⟩, step40835⟩, step40836⟩, step40837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18394 : Forces 13 101 8 [1,4,0,0,0,0,6,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40838 : Forces 13 101 9 [1,4,7,0,0,0,6,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step40839 : Forces 13 101 9 [1,4,7,8,0,0,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step84858 : Forces 13 101 10 [1,4,7,0,8,0,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step84859 : Forces 13 101 10 [1,4,7,9,8,0,6,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step146026 : Forces 13 101 11 [1,4,7,0,8,9,6,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step146027 : Forces 13 101 11 [1,4,7,10,8,9,6,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step387125 : Forces 13 101 14 [1,4,7,0,8,9,6,10,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387126 : Forces 13 101 14 [1,4,7,13,8,9,6,10,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step387127 : Forces 13 101 14 [1,4,7,0,8,9,6,10,13,3,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step387128 : Forces 13 101 14 [1,4,7,0,8,9,6,10,0,3,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step318098 : Forces 13 101 13 [1,4,7,0,8,9,6,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step387125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387127⟩, True.intro⟩, step387128⟩, True.intro⟩
  decide +kernel

theorem step224722 : Forces 13 101 12 [1,4,7,0,8,9,6,10,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318098
  decide +kernel

theorem step146028 : Forces 13 101 11 [1,4,7,0,8,9,6,10,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224722
  decide +kernel

theorem step423855 : Forces 13 101 15 [1,4,7,0,8,9,6,0,10,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step423856 : Forces 13 101 15 [1,4,7,14,8,9,6,0,10,3,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step448109 : Forces 13 101 17 [1,4,7,0,8,9,6,14,10,3,0,2] [16] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step448110 : Forces 13 101 17 [1,4,7,16,8,9,6,14,10,3,0,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step448111 : Forces 13 101 17 [1,4,7,0,8,9,6,14,10,3,16,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step441012 : Forces 13 101 16 [1,4,7,0,8,9,6,14,10,3,0,2] [] Required := by
  refine splitGap ?_ step448109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448111⟩, True.intro⟩
  decide +kernel

theorem step423857 : Forces 13 101 15 [1,4,7,0,8,9,6,14,10,3,0,2] [] Required := by
  refine advance 5 7 ?_ step441012
  decide +kernel

theorem step423858 : Forces 13 101 15 [1,4,7,0,8,9,6,0,10,3,14,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387129 : Forces 13 101 14 [1,4,7,0,8,9,6,0,10,3,0,2] [] Required := by
  refine splitGap ?_ step423855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423857⟩, True.intro⟩, True.intro⟩, step423858⟩, True.intro⟩
  decide +kernel

theorem step318099 : Forces 13 101 13 [1,4,7,0,8,9,6,0,10,3,0,2] [] Required := by
  refine advance 8 10 ?_ step387129
  decide +kernel

theorem step224723 : Forces 13 101 12 [1,4,7,0,8,9,6,0,10,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318099
  decide +kernel

theorem step146029 : Forces 13 101 11 [1,4,7,0,8,9,6,0,10,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224723
  decide +kernel

theorem step146030 : Forces 13 101 11 [1,4,7,0,8,9,6,0,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84860 : Forces 13 101 10 [1,4,7,0,8,9,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146028⟩, step146029⟩, True.intro⟩, step146030⟩, True.intro⟩
  decide +kernel

theorem step146031 : Forces 13 101 11 [1,4,7,0,8,0,6,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146032 : Forces 13 101 11 [1,4,7,10,8,0,6,9,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step387130 : Forces 13 101 14 [1,4,7,0,8,10,6,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387131 : Forces 13 101 14 [1,4,7,13,8,10,6,9,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step387132 : Forces 13 101 14 [1,4,7,0,8,10,6,9,13,3,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step387133 : Forces 13 101 14 [1,4,7,0,8,10,6,9,0,3,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step318100 : Forces 13 101 13 [1,4,7,0,8,10,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step387130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387132⟩, True.intro⟩, step387133⟩, True.intro⟩
  decide +kernel

theorem step224724 : Forces 13 101 12 [1,4,7,0,8,10,6,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318100
  decide +kernel

theorem step146033 : Forces 13 101 11 [1,4,7,0,8,10,6,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224724
  decide +kernel

theorem step146034 : Forces 13 101 11 [1,4,7,0,8,0,6,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146035 : Forces 13 101 11 [1,4,7,0,8,0,6,9,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84861 : Forces 13 101 10 [1,4,7,0,8,0,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146032⟩, True.intro⟩, step146033⟩, True.intro⟩, True.intro⟩, step146034⟩, True.intro⟩, step146035⟩, True.intro⟩
  decide +kernel

theorem step84862 : Forces 13 101 10 [1,4,7,0,8,0,6,0,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84863 : Forces 13 101 10 [1,4,7,0,8,0,6,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40840 : Forces 13 101 9 [1,4,7,0,8,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84859⟩, True.intro⟩, step84860⟩, True.intro⟩, step84861⟩, step84862⟩, True.intro⟩, step84863⟩, True.intro⟩
  decide +kernel

theorem step84864 : Forces 13 101 10 [1,4,7,0,0,8,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step84865 : Forces 13 101 10 [1,4,7,9,0,8,6,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step146036 : Forces 13 101 11 [1,4,7,0,9,8,6,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step146037 : Forces 13 101 11 [1,4,7,10,9,8,6,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step146038 : Forces 13 101 11 [1,4,7,0,9,8,6,10,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step441013 : Forces 13 101 16 [1,4,7,0,9,8,6,0,10,3,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step441014 : Forces 13 101 16 [1,4,7,15,9,8,6,0,10,3,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a4a94838a418420a)] ?_
  decide +kernel

theorem step448112 : Forces 13 101 17 [1,4,7,0,9,8,6,15,10,3,0,2] [16] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step448113 : Forces 13 101 17 [1,4,7,16,9,8,6,15,10,3,0,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step448114 : Forces 13 101 17 [1,4,7,0,9,8,6,15,10,3,16,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step441015 : Forces 13 101 16 [1,4,7,0,9,8,6,15,10,3,0,2] [] Required := by
  refine splitGap ?_ step448112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448114⟩, True.intro⟩
  decide +kernel

theorem step441016 : Forces 13 101 16 [1,4,7,0,9,8,6,0,10,3,15,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step423859 : Forces 13 101 15 [1,4,7,0,9,8,6,0,10,3,0,2] [] Required := by
  refine splitGap ?_ step441013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441015⟩, True.intro⟩, True.intro⟩, step441016⟩, True.intro⟩
  decide +kernel

theorem step387134 : Forces 13 101 14 [1,4,7,0,9,8,6,0,10,3,0,2] [] Required := by
  refine advance 5 7 ?_ step423859
  decide +kernel

theorem step318101 : Forces 13 101 13 [1,4,7,0,9,8,6,0,10,3,0,2] [] Required := by
  refine advance 8 10 ?_ step387134
  decide +kernel

theorem step224725 : Forces 13 101 12 [1,4,7,0,9,8,6,0,10,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318101
  decide +kernel

theorem step146039 : Forces 13 101 11 [1,4,7,0,9,8,6,0,10,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224725
  decide +kernel

theorem step146040 : Forces 13 101 11 [1,4,7,0,9,8,6,0,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84866 : Forces 13 101 10 [1,4,7,0,9,8,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146038⟩, step146039⟩, True.intro⟩, step146040⟩, True.intro⟩
  decide +kernel

theorem step84867 : Forces 13 101 10 [1,4,7,0,0,8,6,9,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step84868 : Forces 13 101 10 [1,4,7,0,0,8,6,0,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84869 : Forces 13 101 10 [1,4,7,0,0,8,6,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40841 : Forces 13 101 9 [1,4,7,0,0,8,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84865⟩, step84866⟩, True.intro⟩, True.intro⟩, step84867⟩, step84868⟩, True.intro⟩, step84869⟩, True.intro⟩
  decide +kernel

theorem step84870 : Forces 13 101 10 [1,4,7,0,0,0,6,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step84871 : Forces 13 101 10 [1,4,7,9,0,0,6,8,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step146041 : Forces 13 101 11 [1,4,7,0,9,0,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146042 : Forces 13 101 11 [1,4,7,10,9,0,6,8,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step146043 : Forces 13 101 11 [1,4,7,0,9,10,6,8,0,3,0,2] [] Required := by
  refine priced 16 [(2,p 0x64c5a8a94940949c58841842082102),(1,p 0x3262d454a4a058841842082102),(1,p 0xc98b50a4a42108)] ?_
  decide +kernel

theorem step146044 : Forces 13 101 11 [1,4,7,0,9,0,6,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146045 : Forces 13 101 11 [1,4,7,0,9,0,6,8,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84872 : Forces 13 101 10 [1,4,7,0,9,0,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146042⟩, True.intro⟩, step146043⟩, True.intro⟩, True.intro⟩, step146044⟩, True.intro⟩, step146045⟩, True.intro⟩
  decide +kernel

theorem step84873 : Forces 13 101 10 [1,4,7,0,0,9,6,8,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step84874 : Forces 13 101 10 [1,4,7,0,0,0,6,8,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84875 : Forces 13 101 10 [1,4,7,0,0,0,6,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40842 : Forces 13 101 9 [1,4,7,0,0,0,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84871⟩, step84872⟩, step84873⟩, True.intro⟩, True.intro⟩, step84874⟩, True.intro⟩, step84875⟩, True.intro⟩
  decide +kernel

theorem step40843 : Forces 13 101 9 [1,4,7,0,0,0,6,0,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step40844 : Forces 13 101 9 [1,4,7,0,0,0,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18395 : Forces 13 101 8 [1,4,7,0,0,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40839⟩, step40840⟩, step40841⟩, True.intro⟩, step40842⟩, step40843⟩, True.intro⟩, step40844⟩, True.intro⟩
  decide +kernel

end Pure13L101
