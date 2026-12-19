import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25784 : Forces 13 101 9 [1,4,0,0,2,0,0,6,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56782 : Forces 13 101 10 [1,4,8,0,2,0,0,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step56783 : Forces 13 101 10 [1,4,8,9,2,0,0,6,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step56784 : Forces 13 101 10 [1,4,8,0,2,9,0,6,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464c4a0a92730939478c41862083102),(277,p 0x3262d464a4a0990730839468c41852082902),(1389,p 0x18b5894a439ce),(556,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step108908 : Forces 13 101 11 [1,4,8,0,2,0,9,6,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step108909 : Forces 13 101 11 [1,4,8,10,2,0,9,6,0,7,0,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step108910 : Forces 13 101 11 [1,4,8,0,2,10,9,6,0,7,0,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step108911 : Forces 13 101 11 [1,4,8,0,2,0,9,6,10,7,0,3] [] Required := by
  refine priced 10002 [(75,p 0xc98b50c5a462d04c831478c41852082902),(373,p 0xc98b50c5a462d04c831478a41852082902),(74,p 0xc98b50c5a462d044831478a41852082902),(299,p 0xc98b50c5a462d044831468a41852082902),(75,p 0x3262d4316922418a34520c2904),(149,p 0x3262d43c73143108),(373,p 0x3262d43c73142908),(149,p 0x3262d43c63142908),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step108912 : Forces 13 101 11 [1,4,8,0,2,0,9,6,0,7,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step56785 : Forces 13 101 10 [1,4,8,0,2,0,9,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step108908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108909⟩, True.intro⟩, step108910⟩, True.intro⟩, True.intro⟩, step108911⟩, True.intro⟩, step108912⟩, True.intro⟩
  decide +kernel

theorem step56786 : Forces 13 101 10 [1,4,8,0,2,0,0,6,9,7,0,3] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(556,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step56787 : Forces 13 101 10 [1,4,8,0,2,0,0,6,0,7,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step25785 : Forces 13 101 9 [1,4,8,0,2,0,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step56782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56783⟩, True.intro⟩, step56784⟩, step56785⟩, True.intro⟩, step56786⟩, True.intro⟩, step56787⟩, True.intro⟩
  decide +kernel

theorem step25786 : Forces 13 101 9 [1,4,0,8,2,0,0,6,0,7,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step56788 : Forces 13 101 10 [1,4,0,0,2,8,0,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step56789 : Forces 13 101 10 [1,4,9,0,2,8,0,6,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464c4a0a92730939478c41862083102),(277,p 0x3262d464a4a0990730839468c41852082902),(1389,p 0x18b5894a439ce),(556,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step56790 : Forces 13 101 10 [1,4,0,9,2,8,0,6,0,7,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a92730939439c834518828c2),(294,p 0x3262d464b4a0990730839439c82c518828c2),(294,p 0x19316a325a504c839841ca2c518828c2),(589,p 0x19316a2a4a5044739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step56791 : Forces 13 101 10 [1,4,0,0,2,8,9,6,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56792 : Forces 13 101 10 [1,4,0,0,2,8,0,6,9,7,0,3] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x19316a16b4911ce60e728d1c318818c2),(256,p 0xc98b50f1ce60e728b1c318818c2),(257,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step175543 : Forces 13 101 12 [1,4,0,0,2,8,0,6,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175544 : Forces 13 101 12 [1,4,11,0,2,8,0,6,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step175545 : Forces 13 101 12 [1,4,0,11,2,8,0,6,0,7,9,3] [] Required := by
  refine priced 9997 [(500,p 0x64c4a0a92730939441c834618830c2),(333,p 0x64c4a0990730839439c834618830c2),(1000,p 0x94a439ce)] ?_
  decide +kernel

theorem step175546 : Forces 13 101 12 [1,4,0,0,2,8,11,6,0,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step353783 : Forces 13 101 14 [1,4,0,0,2,8,0,6,11,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353784 : Forces 13 101 14 [1,4,13,0,2,8,0,6,11,7,9,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step353785 : Forces 13 101 14 [1,4,0,13,2,8,0,6,11,7,9,3] [] Required := by
  refine priced 10002 [(222,p 0xa92730939441c834618830c2),(445,p 0xa92730939441c834618828c2),(222,p 0x990730839441c834618828c2)] ?_
  decide +kernel

theorem step353786 : Forces 13 101 14 [1,4,0,0,2,8,13,6,11,7,9,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step263612 : Forces 13 101 13 [1,4,0,0,2,8,0,6,11,7,9,3] [] Required := by
  refine splitGap ?_ step353783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353784⟩, step353785⟩, True.intro⟩, True.intro⟩, step353786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175547 : Forces 13 101 12 [1,4,0,0,2,8,0,6,11,7,9,3] [] Required := by
  refine advance 10 12 ?_ step263612
  decide +kernel

theorem step108913 : Forces 13 101 11 [1,4,0,0,2,8,0,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step175543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175544⟩, step175545⟩, True.intro⟩, True.intro⟩, step175546⟩, True.intro⟩, step175547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56793 : Forces 13 101 10 [1,4,0,0,2,8,0,6,0,7,9,3] [] Required := by
  refine advance 4 6 ?_ step108913
  decide +kernel

theorem step25787 : Forces 13 101 9 [1,4,0,0,2,8,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step56788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56789⟩, step56790⟩, True.intro⟩, True.intro⟩, step56791⟩, True.intro⟩, step56792⟩, True.intro⟩, step56793⟩, True.intro⟩
  decide +kernel

theorem step56794 : Forces 13 101 10 [1,4,0,0,2,0,8,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56795 : Forces 13 101 10 [1,4,9,0,2,0,8,6,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step56796 : Forces 13 101 10 [1,4,0,9,2,0,8,6,0,7,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step56797 : Forces 13 101 10 [1,4,0,0,2,9,8,6,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56798 : Forces 13 101 10 [1,4,0,0,2,0,8,6,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step108914 : Forces 13 101 11 [1,4,0,0,2,0,8,6,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step108915 : Forces 13 101 11 [1,4,10,0,2,0,8,6,0,7,9,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step108916 : Forces 13 101 11 [1,4,0,10,2,0,8,6,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108917 : Forces 13 101 11 [1,4,0,0,2,10,8,6,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step108918 : Forces 13 101 11 [1,4,0,0,2,0,8,6,10,7,9,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step56799 : Forces 13 101 10 [1,4,0,0,2,0,8,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step108914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108915⟩, step108916⟩, True.intro⟩, step108917⟩, True.intro⟩, True.intro⟩, step108918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25788 : Forces 13 101 9 [1,4,0,0,2,0,8,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step56794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56795⟩, step56796⟩, True.intro⟩, step56797⟩, True.intro⟩, True.intro⟩, step56798⟩, True.intro⟩, step56799⟩, True.intro⟩
  decide +kernel

theorem step25789 : Forces 13 101 9 [1,4,0,0,2,0,0,6,8,7,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step56800 : Forces 13 101 10 [1,4,0,0,2,0,0,6,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56801 : Forces 13 101 10 [1,4,9,0,2,0,0,6,0,7,8,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step56802 : Forces 13 101 10 [1,4,0,9,2,0,0,6,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56803 : Forces 13 101 10 [1,4,0,0,2,9,0,6,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56804 : Forces 13 101 10 [1,4,0,0,2,0,9,6,0,7,8,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step56805 : Forces 13 101 10 [1,4,0,0,2,0,0,6,9,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step25790 : Forces 13 101 9 [1,4,0,0,2,0,0,6,0,7,8,3] [] Required := by
  refine splitGap ?_ step56800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56801⟩, step56802⟩, True.intro⟩, step56803⟩, step56804⟩, True.intro⟩, step56805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11687 : Forces 13 101 8 [1,4,0,0,2,0,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step25784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25785⟩, step25786⟩, True.intro⟩, step25787⟩, step25788⟩, True.intro⟩, step25789⟩, True.intro⟩, step25790⟩, True.intro⟩
  decide +kernel

theorem step25791 : Forces 13 101 9 [1,4,0,0,2,0,0,6,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56806 : Forces 13 101 10 [1,4,8,0,2,0,0,6,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step56807 : Forces 13 101 10 [1,4,8,9,2,0,0,6,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step56808 : Forces 13 101 10 [1,4,8,0,2,9,0,6,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x1964b4a0990730839478c41862083102),(3846,p 0x5494a439ce)] ?_
  decide +kernel

theorem step175548 : Forces 13 101 12 [1,4,8,0,2,0,9,6,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175549 : Forces 13 101 12 [1,4,8,11,2,0,9,6,0,0,7,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175550 : Forces 13 101 12 [1,4,8,0,2,11,9,6,0,0,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406236 : Forces 13 101 15 [1,4,8,0,2,0,9,6,11,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406237 : Forces 13 101 15 [1,4,8,14,2,0,9,6,11,0,7,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step406238 : Forces 13 101 15 [1,4,8,0,2,14,9,6,11,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step444839 : Forces 13 101 17 [1,4,8,0,2,0,9,6,11,14,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444840 : Forces 13 101 17 [1,4,8,16,2,0,9,6,11,14,7,3] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step444841 : Forces 13 101 17 [1,4,8,0,2,16,9,6,11,14,7,3] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step433086 : Forces 13 101 16 [1,4,8,0,2,0,9,6,11,14,7,3] [] Required := by
  refine splitGap ?_ step444839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444840⟩, True.intro⟩, step444841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406239 : Forces 13 101 15 [1,4,8,0,2,0,9,6,11,14,7,3] [] Required := by
  refine advance 6 8 ?_ step433086
  decide +kernel

theorem step353787 : Forces 13 101 14 [1,4,8,0,2,0,9,6,11,0,7,3] [] Required := by
  refine splitGap ?_ step406236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406237⟩, True.intro⟩, step406238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263613 : Forces 13 101 13 [1,4,8,0,2,0,9,6,11,0,7,3] [] Required := by
  refine advance 0 3 ?_ step353787
  decide +kernel

theorem step175551 : Forces 13 101 12 [1,4,8,0,2,0,9,6,11,0,7,3] [] Required := by
  refine advance 1 3 ?_ step263613
  decide +kernel

theorem step406240 : Forces 13 101 15 [1,4,8,0,2,0,9,6,0,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step406241 : Forces 13 101 15 [1,4,8,14,2,0,9,6,0,11,7,3] [] Required := by
  refine priced 10003 [(571,p 0x64c4a0524e4483143188),(858,p 0x54a4a04a4e4483143188)] ?_
  decide +kernel

theorem step406242 : Forces 13 101 15 [1,4,8,0,2,14,9,6,0,11,7,3] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step444842 : Forces 13 101 17 [1,4,8,0,2,0,9,6,14,11,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444843 : Forces 13 101 17 [1,4,8,16,2,0,9,6,14,11,7,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step444844 : Forces 13 101 17 [1,4,8,0,2,16,9,6,14,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step433087 : Forces 13 101 16 [1,4,8,0,2,0,9,6,14,11,7,3] [] Required := by
  refine splitGap ?_ step444842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444843⟩, True.intro⟩, step444844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406243 : Forces 13 101 15 [1,4,8,0,2,0,9,6,14,11,7,3] [] Required := by
  refine advance 6 8 ?_ step433087
  decide +kernel

theorem step353788 : Forces 13 101 14 [1,4,8,0,2,0,9,6,0,11,7,3] [] Required := by
  refine splitGap ?_ step406240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406241⟩, True.intro⟩, step406242⟩, True.intro⟩, True.intro⟩, step406243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263614 : Forces 13 101 13 [1,4,8,0,2,0,9,6,0,11,7,3] [] Required := by
  refine advance 0 3 ?_ step353788
  decide +kernel

theorem step175552 : Forces 13 101 12 [1,4,8,0,2,0,9,6,0,11,7,3] [] Required := by
  refine advance 1 3 ?_ step263614
  decide +kernel

theorem step108919 : Forces 13 101 11 [1,4,8,0,2,0,9,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step175548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175549⟩, True.intro⟩, step175550⟩, True.intro⟩, True.intro⟩, step175551⟩, step175552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56809 : Forces 13 101 10 [1,4,8,0,2,0,9,6,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108919
  decide +kernel

theorem step56810 : Forces 13 101 10 [1,4,8,0,2,0,0,6,9,0,7,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step56811 : Forces 13 101 10 [1,4,8,0,2,0,0,6,0,9,7,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step25792 : Forces 13 101 9 [1,4,8,0,2,0,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step56806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56807⟩, True.intro⟩, step56808⟩, step56809⟩, True.intro⟩, step56810⟩, step56811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25793 : Forces 13 101 9 [1,4,0,8,2,0,0,6,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step25794 : Forces 13 101 9 [1,4,0,0,2,8,0,6,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step56812 : Forces 13 101 10 [1,4,0,0,2,0,8,6,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56813 : Forces 13 101 10 [1,4,9,0,2,0,8,6,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step56814 : Forces 13 101 10 [1,4,0,9,2,0,8,6,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x1964b4a0524e448314418834518828c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step56815 : Forces 13 101 10 [1,4,0,0,2,9,8,6,0,0,7,3] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x32a92940d1c318818c2),(714,p 0x32992940b1c318818c2),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step56816 : Forces 13 101 10 [1,4,0,0,2,0,8,6,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175553 : Forces 13 101 12 [1,4,0,0,2,0,8,6,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175554 : Forces 13 101 12 [1,4,11,0,2,0,8,6,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263615 : Forces 13 101 13 [1,4,0,11,2,0,8,6,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step263616 : Forces 13 101 13 [1,4,12,11,2,0,8,6,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263617 : Forces 13 101 13 [1,4,0,11,2,12,8,6,0,9,7,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step263618 : Forces 13 101 13 [1,4,0,11,2,0,8,6,12,9,7,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175555 : Forces 13 101 12 [1,4,0,11,2,0,8,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step263615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263616⟩, True.intro⟩, True.intro⟩, step263617⟩, True.intro⟩, True.intro⟩, step263618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175556 : Forces 13 101 12 [1,4,0,0,2,11,8,6,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175557 : Forces 13 101 12 [1,4,0,0,2,0,8,6,11,9,7,3] [] Required := by
  refine priced 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step108920 : Forces 13 101 11 [1,4,0,0,2,0,8,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step175553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175554⟩, step175555⟩, True.intro⟩, step175556⟩, True.intro⟩, True.intro⟩, step175557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56817 : Forces 13 101 10 [1,4,0,0,2,0,8,6,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108920
  decide +kernel

theorem step25795 : Forces 13 101 9 [1,4,0,0,2,0,8,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step56812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56813⟩, step56814⟩, True.intro⟩, step56815⟩, True.intro⟩, True.intro⟩, step56816⟩, step56817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25796 : Forces 13 101 9 [1,4,0,0,2,0,0,6,8,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step56818 : Forces 13 101 10 [1,4,0,0,2,0,0,6,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56819 : Forces 13 101 10 [1,4,9,0,2,0,0,6,0,8,7,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step56820 : Forces 13 101 10 [1,4,0,9,2,0,0,6,0,8,7,3] [] Required := by
  refine priced 9 [(1,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step263619 : Forces 13 101 13 [1,4,0,0,2,9,0,6,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step353789 : Forces 13 101 14 [1,4,12,0,2,9,0,6,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step353790 : Forces 13 101 14 [1,4,12,13,2,9,0,6,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step406244 : Forces 13 101 15 [1,4,12,0,2,9,13,6,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step406245 : Forces 13 101 15 [1,4,12,14,2,9,13,6,0,8,7,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step406246 : Forces 13 101 15 [1,4,12,0,2,9,13,6,14,8,7,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step353791 : Forces 13 101 14 [1,4,12,0,2,9,13,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step406244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353792 : Forces 13 101 14 [1,4,12,0,2,9,0,6,13,8,7,3] [] Required := by
  refine priced 2 [(1,p 0x839c2908)] ?_
  decide +kernel

theorem step263620 : Forces 13 101 13 [1,4,12,0,2,9,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step353789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353790⟩, True.intro⟩, True.intro⟩, step353791⟩, True.intro⟩, step353792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263621 : Forces 13 101 13 [1,4,0,12,2,9,0,6,0,8,7,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step263622 : Forces 13 101 13 [1,4,0,0,2,9,12,6,0,8,7,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step263623 : Forces 13 101 13 [1,4,0,0,2,9,0,6,12,8,7,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step175558 : Forces 13 101 12 [1,4,0,0,2,9,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step263619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263620⟩, step263621⟩, True.intro⟩, True.intro⟩, step263622⟩, True.intro⟩, step263623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108921 : Forces 13 101 11 [1,4,0,0,2,9,0,6,0,8,7,3] [] Required := by
  refine advance 4 6 ?_ step175558
  decide +kernel

theorem step56821 : Forces 13 101 10 [1,4,0,0,2,9,0,6,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108921
  decide +kernel

theorem step56822 : Forces 13 101 10 [1,4,0,0,2,0,9,6,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step56823 : Forces 13 101 10 [1,4,0,0,2,0,0,6,9,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step25797 : Forces 13 101 9 [1,4,0,0,2,0,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step56818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56819⟩, step56820⟩, True.intro⟩, step56821⟩, step56822⟩, True.intro⟩, step56823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11688 : Forces 13 101 8 [1,4,0,0,2,0,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step25791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25792⟩, step25793⟩, True.intro⟩, step25794⟩, step25795⟩, True.intro⟩, step25796⟩, step25797⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
