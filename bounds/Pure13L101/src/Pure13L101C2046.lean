import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97348 : Forces 13 101 10 [4,1,0,0,7,3,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step97349 : Forces 13 101 10 [4,1,9,0,7,3,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step97350 : Forces 13 101 10 [4,1,0,9,7,3,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x32cb2992730839441c834618830c2),(834,p 0xba689e39cc)] ?_
  decide +kernel

theorem step97351 : Forces 13 101 10 [4,1,0,0,7,3,9,0,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x154c842048e18c4),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step249866 : Forces 13 101 12 [4,1,0,0,7,3,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249867 : Forces 13 101 12 [4,1,11,0,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step249868 : Forces 13 101 12 [4,1,0,11,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(533,p 0x1964c4a0a94730939441c834618830c2),(267,p 0x1964c4a0992730839439c834618830c2),(133,p 0xcaa4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step249869 : Forces 13 101 12 [4,1,0,0,7,3,11,9,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step346858 : Forces 13 101 13 [4,1,0,0,7,3,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step346859 : Forces 13 101 13 [4,1,12,0,7,3,0,9,11,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520992730939478c41862083102),(2308,p 0xa52839ce)] ?_
  decide +kernel

theorem step346860 : Forces 13 101 13 [4,1,0,12,7,3,0,9,11,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step346861 : Forces 13 101 13 [4,1,0,0,7,3,12,9,11,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314814a39134618830c2),(1429,p 0xc94a48d1c318818c2),(714,p 0xa52848e18c4)] ?_
  decide +kernel

theorem step346862 : Forces 13 101 13 [4,1,0,0,7,3,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249870 : Forces 13 101 12 [4,1,0,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step346858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346859⟩, step346860⟩, True.intro⟩, True.intro⟩, step346861⟩, True.intro⟩, True.intro⟩, step346862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346863 : Forces 13 101 13 [4,1,0,0,7,3,0,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step346864 : Forces 13 101 13 [4,1,12,0,7,3,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346865 : Forces 13 101 13 [4,1,0,12,7,3,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step346866 : Forces 13 101 13 [4,1,0,0,7,3,12,9,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step402814 : Forces 13 101 14 [4,1,0,0,7,3,0,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step444252 : Forces 13 101 16 [4,1,13,0,7,3,0,9,12,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step444253 : Forces 13 101 16 [4,1,13,15,7,3,0,9,12,11,6,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step444254 : Forces 13 101 16 [4,1,13,0,7,3,15,9,12,11,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step431551 : Forces 13 101 15 [4,1,13,0,7,3,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step444252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444253⟩, True.intro⟩, True.intro⟩, step444254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402815 : Forces 13 101 14 [4,1,13,0,7,3,0,9,12,11,6,2] [] Required := by
  refine advance 1 3 ?_ step431551
  decide +kernel

theorem step402816 : Forces 13 101 14 [4,1,0,13,7,3,0,9,12,11,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step402817 : Forces 13 101 14 [4,1,0,0,7,3,13,9,12,11,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step346867 : Forces 13 101 13 [4,1,0,0,7,3,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step402814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402815⟩, step402816⟩, True.intro⟩, True.intro⟩, step402817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249871 : Forces 13 101 12 [4,1,0,0,7,3,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step346863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346864⟩, step346865⟩, True.intro⟩, True.intro⟩, step346866⟩, True.intro⟩, step346867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163201 : Forces 13 101 11 [4,1,0,0,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step249866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249867⟩, step249868⟩, True.intro⟩, True.intro⟩, step249869⟩, True.intro⟩, step249870⟩, step249871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97352 : Forces 13 101 10 [4,1,0,0,7,3,0,9,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step163201
  decide +kernel

theorem step249872 : Forces 13 101 12 [4,1,0,0,7,3,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step249873 : Forces 13 101 12 [4,1,11,0,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x19314932a92730939478c41862083102),(333,p 0xc94a4933c73982108),(1000,p 0x16a5113c73982108)] ?_
  decide +kernel

theorem step249874 : Forces 13 101 12 [4,1,0,11,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(1667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step346868 : Forces 13 101 13 [4,1,0,0,7,3,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step346869 : Forces 13 101 13 [4,1,12,0,7,3,11,0,9,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xc98a495250710830841478c41862082902),(4167,p 0xa5284210)] ?_
  decide +kernel

theorem step346870 : Forces 13 101 13 [4,1,0,12,7,3,11,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9283894184a0a34618830c2),(834,p 0xa5284210)] ?_
  decide +kernel

theorem step346871 : Forces 13 101 13 [4,1,0,0,7,3,11,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step346872 : Forces 13 101 13 [4,1,0,0,7,3,11,0,9,12,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step249875 : Forces 13 101 12 [4,1,0,0,7,3,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step346868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346869⟩, step346870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346871⟩, True.intro⟩, step346872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346873 : Forces 13 101 13 [4,1,0,0,7,3,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step346874 : Forces 13 101 13 [4,1,12,0,7,3,0,11,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a92730939478c41862083102),(1539,p 0xa52839ce)] ?_
  decide +kernel

theorem step346875 : Forces 13 101 13 [4,1,0,12,7,3,0,11,9,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step402818 : Forces 13 101 14 [4,1,0,0,7,3,12,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402819 : Forces 13 101 14 [4,1,13,0,7,3,12,11,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step402820 : Forces 13 101 14 [4,1,0,13,7,3,12,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step402821 : Forces 13 101 14 [4,1,0,0,7,3,12,11,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step346876 : Forces 13 101 13 [4,1,0,0,7,3,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step402818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402819⟩, step402820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346877 : Forces 13 101 13 [4,1,0,0,7,3,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249876 : Forces 13 101 12 [4,1,0,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step346873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346874⟩, step346875⟩, True.intro⟩, True.intro⟩, step346876⟩, True.intro⟩, True.intro⟩, step346877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346878 : Forces 13 101 13 [4,1,0,0,7,3,0,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step346879 : Forces 13 101 13 [4,1,12,0,7,3,0,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346880 : Forces 13 101 13 [4,1,0,12,7,3,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step346881 : Forces 13 101 13 [4,1,0,0,7,3,12,0,9,11,6,2] [] Required := by
  refine priced 9 [(2,p 0x13210710830d1c318818c2),(1,p 0x10840d1c318818c2)] ?_
  decide +kernel

theorem step402822 : Forces 13 101 14 [4,1,0,0,7,3,0,12,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step402823 : Forces 13 101 14 [4,1,13,0,7,3,0,12,9,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step402824 : Forces 13 101 14 [4,1,0,13,7,3,0,12,9,11,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step402825 : Forces 13 101 14 [4,1,0,0,7,3,13,12,9,11,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step346882 : Forces 13 101 13 [4,1,0,0,7,3,0,12,9,11,6,2] [] Required := by
  refine splitGap ?_ step402822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402823⟩, step402824⟩, True.intro⟩, True.intro⟩, step402825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249877 : Forces 13 101 12 [4,1,0,0,7,3,0,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step346878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346879⟩, step346880⟩, True.intro⟩, True.intro⟩, step346881⟩, step346882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163202 : Forces 13 101 11 [4,1,0,0,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249873⟩, step249874⟩, True.intro⟩, True.intro⟩, step249875⟩, step249876⟩, True.intro⟩, step249877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97353 : Forces 13 101 10 [4,1,0,0,7,3,0,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step163202
  decide +kernel

theorem step249878 : Forces 13 101 12 [4,1,0,0,7,3,0,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step249879 : Forces 13 101 12 [4,1,11,0,7,3,0,0,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73982908)] ?_
  decide +kernel

theorem step249880 : Forces 13 101 12 [4,1,0,11,7,3,0,0,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x1544f1ce60e18c4)] ?_
  decide +kernel

theorem step249881 : Forces 13 101 12 [4,1,0,0,7,3,11,0,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step346883 : Forces 13 101 13 [4,1,0,0,7,3,0,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step346884 : Forces 13 101 13 [4,1,12,0,7,3,0,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402826 : Forces 13 101 14 [4,1,0,12,7,3,0,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step402827 : Forces 13 101 14 [4,1,13,12,7,3,0,11,0,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step402828 : Forces 13 101 14 [4,1,0,12,7,3,13,11,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x324a501c318818c2),(2,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step402829 : Forces 13 101 14 [4,1,0,12,7,3,0,11,13,9,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step346885 : Forces 13 101 13 [4,1,0,12,7,3,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step402826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402828⟩, True.intro⟩, step402829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346886 : Forces 13 101 13 [4,1,0,0,7,3,12,11,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step402830 : Forces 13 101 14 [4,1,0,0,7,3,0,11,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step402831 : Forces 13 101 14 [4,1,13,0,7,3,0,11,12,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step402832 : Forces 13 101 14 [4,1,0,13,7,3,0,11,12,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step402833 : Forces 13 101 14 [4,1,0,0,7,3,13,11,12,9,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step346887 : Forces 13 101 13 [4,1,0,0,7,3,0,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step402830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402831⟩, step402832⟩, True.intro⟩, True.intro⟩, step402833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249882 : Forces 13 101 12 [4,1,0,0,7,3,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step346883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346884⟩, step346885⟩, True.intro⟩, True.intro⟩, step346886⟩, True.intro⟩, step346887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249883 : Forces 13 101 12 [4,1,0,0,7,3,0,0,11,9,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step163203 : Forces 13 101 11 [4,1,0,0,7,3,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step249878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249879⟩, step249880⟩, True.intro⟩, True.intro⟩, step249881⟩, step249882⟩, step249883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97354 : Forces 13 101 10 [4,1,0,0,7,3,0,0,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step163203
  decide +kernel

theorem step47452 : Forces 13 101 9 [4,1,0,0,7,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97349⟩, step97350⟩, True.intro⟩, True.intro⟩, step97351⟩, step97352⟩, step97353⟩, step97354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20692 : Forces 13 101 8 [4,1,0,0,7,3,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47452
  decide +kernel

theorem step97355 : Forces 13 101 10 [4,1,0,0,0,3,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step97356 : Forces 13 101 10 [4,1,9,0,0,3,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step249884 : Forces 13 101 12 [4,1,0,9,0,3,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step249885 : Forces 13 101 12 [4,1,11,9,0,3,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x32ca64a0e21061e3148),(667,p 0x329a6420e21061e3148)] ?_
  decide +kernel

theorem step249886 : Forces 13 101 12 [4,1,0,9,11,3,7,0,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6554c841c420c24418818c2),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step346888 : Forces 13 101 13 [4,1,0,9,0,3,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step346889 : Forces 13 101 13 [4,1,12,9,0,3,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step346890 : Forces 13 101 13 [4,1,0,9,12,3,7,11,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step346891 : Forces 13 101 13 [4,1,0,9,0,3,7,11,12,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(417,p 0x1931491e314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step346892 : Forces 13 101 13 [4,1,0,9,0,3,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step249887 : Forces 13 101 12 [4,1,0,9,0,3,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step346888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346889⟩, True.intro⟩, step346890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346891⟩, step346892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249888 : Forces 13 101 12 [4,1,0,9,0,3,7,0,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step346893 : Forces 13 101 13 [4,1,0,9,0,3,7,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step346894 : Forces 13 101 13 [4,1,12,9,0,3,7,0,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346895 : Forces 13 101 13 [4,1,0,9,12,3,7,0,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x194c941c420c24418820c2)] ?_
  decide +kernel

theorem step346896 : Forces 13 101 13 [4,1,0,9,0,3,7,12,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step346897 : Forces 13 101 13 [4,1,0,9,0,3,7,0,12,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step249889 : Forces 13 101 12 [4,1,0,9,0,3,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step346893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346894⟩, True.intro⟩, step346895⟩, True.intro⟩, True.intro⟩, step346896⟩, step346897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163204 : Forces 13 101 11 [4,1,0,9,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step249884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249885⟩, True.intro⟩, step249886⟩, True.intro⟩, True.intro⟩, step249887⟩, step249888⟩, step249889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97357 : Forces 13 101 10 [4,1,0,9,0,3,7,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step163204
  decide +kernel

theorem step97358 : Forces 13 101 10 [4,1,0,0,9,3,7,0,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x154c842048e18c4),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step97359 : Forces 13 101 10 [4,1,0,0,0,3,7,9,0,0,6,2] [] Required := by
  refine priced 10001 [(789,p 0x32c94940949c4a4c44f24418820c2),(264,p 0x32a92940949c4a4c44d24418820c2),(263,p 0xcaa4a503cd24418818c2),(789,p 0xca64a503491c318818c2),(790,p 0x2108)] ?_
  decide +kernel

theorem step249890 : Forces 13 101 12 [4,1,0,0,0,3,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step249891 : Forces 13 101 12 [4,1,11,0,0,3,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step249892 : Forces 13 101 12 [4,1,0,11,0,3,7,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step346898 : Forces 13 101 13 [4,1,0,0,11,3,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step346899 : Forces 13 101 13 [4,1,12,0,11,3,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step346900 : Forces 13 101 13 [4,1,0,12,11,3,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a24418820c2),(834,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step346901 : Forces 13 101 13 [4,1,0,0,11,3,7,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step346902 : Forces 13 101 13 [4,1,0,0,11,3,7,0,9,12,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step249893 : Forces 13 101 12 [4,1,0,0,11,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step346898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346899⟩, step346900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346901⟩, True.intro⟩, step346902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249894 : Forces 13 101 12 [4,1,0,0,0,3,7,11,9,0,6,2] [] Required := by
  refine priced 9999 [(385,p 0x64c524529044f24418820c2),(384,p 0x64c524529044d24418820c2),(385,p 0x32629244d24418820c2),(384,p 0x3262923cd24418820c2),(385,p 0x1a48e18c4)] ?_
  decide +kernel

theorem step249895 : Forces 13 101 12 [4,1,0,0,0,3,7,0,9,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step163205 : Forces 13 101 11 [4,1,0,0,0,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249891⟩, step249892⟩, step249893⟩, True.intro⟩, True.intro⟩, step249894⟩, True.intro⟩, step249895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97360 : Forces 13 101 10 [4,1,0,0,0,3,7,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step163205
  decide +kernel

theorem step249896 : Forces 13 101 12 [4,1,0,0,0,3,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step249897 : Forces 13 101 12 [4,1,11,0,0,3,7,0,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x1321081a2108)] ?_
  decide +kernel

theorem step346903 : Forces 13 101 13 [4,1,0,11,0,3,7,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step346904 : Forces 13 101 13 [4,1,12,11,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346905 : Forces 13 101 13 [4,1,0,11,12,3,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step402834 : Forces 13 101 14 [4,1,0,11,0,3,7,12,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402835 : Forces 13 101 14 [4,1,13,11,0,3,7,12,0,9,6,2] [] Required := by
  refine priced 8 [(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step402836 : Forces 13 101 14 [4,1,0,11,13,3,7,12,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x25290e18c4)] ?_
  decide +kernel

theorem step402837 : Forces 13 101 14 [4,1,0,11,0,3,7,12,13,9,6,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step346906 : Forces 13 101 13 [4,1,0,11,0,3,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step402834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402835⟩, True.intro⟩, step402836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346907 : Forces 13 101 13 [4,1,0,11,0,3,7,0,12,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step249898 : Forces 13 101 12 [4,1,0,11,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step346903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346904⟩, True.intro⟩, step346905⟩, True.intro⟩, True.intro⟩, step346906⟩, step346907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249899 : Forces 13 101 12 [4,1,0,0,11,3,7,0,0,9,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x99084091c318818c2),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step249900 : Forces 13 101 12 [4,1,0,0,0,3,7,11,0,9,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a503cb1c318818c2),(1666,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step249901 : Forces 13 101 12 [4,1,0,0,0,3,7,0,11,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step163206 : Forces 13 101 11 [4,1,0,0,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step249896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249897⟩, step249898⟩, step249899⟩, True.intro⟩, True.intro⟩, step249900⟩, step249901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97361 : Forces 13 101 10 [4,1,0,0,0,3,7,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step163206
  decide +kernel

theorem step47453 : Forces 13 101 9 [4,1,0,0,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97356⟩, step97357⟩, step97358⟩, True.intro⟩, True.intro⟩, step97359⟩, step97360⟩, step97361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20693 : Forces 13 101 8 [4,1,0,0,0,3,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47453
  decide +kernel

end Pure13L101
