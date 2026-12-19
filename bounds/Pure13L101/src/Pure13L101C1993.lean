import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47168 : Forces 13 101 9 [3,1,0,0,0,7,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47169 : Forces 13 101 9 [3,1,8,0,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step96798 : Forces 13 101 10 [3,1,0,8,0,7,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96799 : Forces 13 101 10 [3,1,9,8,0,7,0,6,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96800 : Forces 13 101 10 [3,1,0,8,9,7,0,6,0,5,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step161789 : Forces 13 101 11 [3,1,0,8,0,7,9,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161790 : Forces 13 101 11 [3,1,10,8,0,7,9,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step161791 : Forces 13 101 11 [3,1,0,8,10,7,9,6,0,5,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step161792 : Forces 13 101 11 [3,1,0,8,0,7,9,6,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161793 : Forces 13 101 11 [3,1,0,8,0,7,9,6,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96801 : Forces 13 101 10 [3,1,0,8,0,7,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161790⟩, True.intro⟩, step161791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161792⟩, True.intro⟩, step161793⟩, True.intro⟩
  decide +kernel

theorem step96802 : Forces 13 101 10 [3,1,0,8,0,7,0,6,9,5,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step161794 : Forces 13 101 11 [3,1,0,8,0,7,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161795 : Forces 13 101 11 [3,1,10,8,0,7,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342929 : Forces 13 101 13 [3,1,0,8,10,7,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342930 : Forces 13 101 13 [3,1,12,8,10,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342931 : Forces 13 101 13 [3,1,0,8,10,7,12,6,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342932 : Forces 13 101 13 [3,1,0,8,10,7,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246797 : Forces 13 101 12 [3,1,0,8,10,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342931⟩, True.intro⟩, step342932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161796 : Forces 13 101 11 [3,1,0,8,10,7,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246797
  decide +kernel

theorem step161797 : Forces 13 101 11 [3,1,0,8,0,7,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161798 : Forces 13 101 11 [3,1,0,8,0,7,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96803 : Forces 13 101 10 [3,1,0,8,0,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161795⟩, True.intro⟩, step161796⟩, True.intro⟩, step161797⟩, True.intro⟩, step161798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47170 : Forces 13 101 9 [3,1,0,8,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96799⟩, True.intro⟩, step96800⟩, True.intro⟩, step96801⟩, True.intro⟩, step96802⟩, True.intro⟩, step96803⟩, True.intro⟩
  decide +kernel

theorem step96804 : Forces 13 101 10 [3,1,0,0,8,7,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246798 : Forces 13 101 12 [3,1,9,0,8,7,0,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step246799 : Forces 13 101 12 [3,1,9,11,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step246800 : Forces 13 101 12 [3,1,9,0,8,7,11,6,0,5,0,2] [] Required := by
  refine priced 4 [(1,p 0x19316a2a52502c420c2104)] ?_
  decide +kernel

theorem step246801 : Forces 13 101 12 [3,1,9,0,8,7,0,6,11,5,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step246802 : Forces 13 101 12 [3,1,9,0,8,7,0,6,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step161799 : Forces 13 101 11 [3,1,9,0,8,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246799⟩, True.intro⟩, True.intro⟩, step246800⟩, True.intro⟩, step246801⟩, True.intro⟩, step246802⟩, True.intro⟩
  decide +kernel

theorem step96805 : Forces 13 101 10 [3,1,9,0,8,7,0,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step161799
  decide +kernel

theorem step96806 : Forces 13 101 10 [3,1,0,9,8,7,0,6,0,5,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96807 : Forces 13 101 10 [3,1,0,0,8,7,9,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step96808 : Forces 13 101 10 [3,1,0,0,8,7,0,6,9,5,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step161800 : Forces 13 101 11 [3,1,0,0,8,7,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step161801 : Forces 13 101 11 [3,1,10,0,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342933 : Forces 13 101 13 [3,1,0,10,8,7,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342934 : Forces 13 101 13 [3,1,12,10,8,7,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342935 : Forces 13 101 13 [3,1,0,10,8,7,12,6,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342936 : Forces 13 101 13 [3,1,0,10,8,7,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step246803 : Forces 13 101 12 [3,1,0,10,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342935⟩, True.intro⟩, step342936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161802 : Forces 13 101 11 [3,1,0,10,8,7,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246803
  decide +kernel

theorem step161803 : Forces 13 101 11 [3,1,0,0,8,7,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161804 : Forces 13 101 11 [3,1,0,0,8,7,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96809 : Forces 13 101 10 [3,1,0,0,8,7,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161801⟩, step161802⟩, True.intro⟩, True.intro⟩, step161803⟩, True.intro⟩, step161804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47171 : Forces 13 101 9 [3,1,0,0,8,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96805⟩, step96806⟩, True.intro⟩, True.intro⟩, step96807⟩, True.intro⟩, step96808⟩, True.intro⟩, step96809⟩, True.intro⟩
  decide +kernel

theorem step96810 : Forces 13 101 10 [3,1,0,0,0,7,8,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96811 : Forces 13 101 10 [3,1,9,0,0,7,8,6,0,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step161805 : Forces 13 101 11 [3,1,0,9,0,7,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161806 : Forces 13 101 11 [3,1,10,9,0,7,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161807 : Forces 13 101 11 [3,1,0,9,10,7,8,6,0,5,0,2] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step161808 : Forces 13 101 11 [3,1,0,9,0,7,8,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161809 : Forces 13 101 11 [3,1,0,9,0,7,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96812 : Forces 13 101 10 [3,1,0,9,0,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161806⟩, True.intro⟩, step161807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161808⟩, True.intro⟩, step161809⟩, True.intro⟩
  decide +kernel

theorem step161810 : Forces 13 101 11 [3,1,0,0,9,7,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step161811 : Forces 13 101 11 [3,1,10,0,9,7,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161812 : Forces 13 101 11 [3,1,0,10,9,7,8,6,0,5,0,2] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step161813 : Forces 13 101 11 [3,1,0,0,9,7,8,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161814 : Forces 13 101 11 [3,1,0,0,9,7,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96813 : Forces 13 101 10 [3,1,0,0,9,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161811⟩, step161812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161813⟩, True.intro⟩, step161814⟩, True.intro⟩
  decide +kernel

theorem step96814 : Forces 13 101 10 [3,1,0,0,0,7,8,6,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step96815 : Forces 13 101 10 [3,1,0,0,0,7,8,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47172 : Forces 13 101 9 [3,1,0,0,0,7,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96811⟩, step96812⟩, step96813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96814⟩, True.intro⟩, step96815⟩, True.intro⟩
  decide +kernel

theorem step47173 : Forces 13 101 9 [3,1,0,0,0,7,0,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96816 : Forces 13 101 10 [3,1,0,0,0,7,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96817 : Forces 13 101 10 [3,1,9,0,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246804 : Forces 13 101 12 [3,1,0,9,0,7,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246805 : Forces 13 101 12 [3,1,11,9,0,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342937 : Forces 13 101 13 [3,1,0,9,11,7,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342938 : Forces 13 101 13 [3,1,12,9,11,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342939 : Forces 13 101 13 [3,1,0,9,11,7,12,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342940 : Forces 13 101 13 [3,1,0,9,11,7,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246806 : Forces 13 101 12 [3,1,0,9,11,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342939⟩, True.intro⟩, step342940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342941 : Forces 13 101 13 [3,1,0,9,0,7,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342942 : Forces 13 101 13 [3,1,12,9,0,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430945 : Forces 13 101 15 [3,1,0,9,12,7,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430946 : Forces 13 101 15 [3,1,14,9,12,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430947 : Forces 13 101 15 [3,1,0,9,12,7,11,6,14,5,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step400926 : Forces 13 101 14 [3,1,0,9,12,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342943 : Forces 13 101 13 [3,1,0,9,12,7,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400926
  decide +kernel

theorem step342944 : Forces 13 101 13 [3,1,0,9,0,7,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246807 : Forces 13 101 12 [3,1,0,9,0,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342942⟩, True.intro⟩, step342943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246808 : Forces 13 101 12 [3,1,0,9,0,7,0,6,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161815 : Forces 13 101 11 [3,1,0,9,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step246804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246805⟩, True.intro⟩, step246806⟩, True.intro⟩, step246807⟩, True.intro⟩, step246808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96818 : Forces 13 101 10 [3,1,0,9,0,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161815
  decide +kernel

theorem step246809 : Forces 13 101 12 [3,1,0,0,9,7,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246810 : Forces 13 101 12 [3,1,11,0,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342945 : Forces 13 101 13 [3,1,0,11,9,7,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342946 : Forces 13 101 13 [3,1,12,11,9,7,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430948 : Forces 13 101 15 [3,1,0,11,9,7,12,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430949 : Forces 13 101 15 [3,1,14,11,9,7,12,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430950 : Forces 13 101 15 [3,1,0,11,9,7,12,6,14,5,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step400927 : Forces 13 101 14 [3,1,0,11,9,7,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342947 : Forces 13 101 13 [3,1,0,11,9,7,12,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400927
  decide +kernel

theorem step342948 : Forces 13 101 13 [3,1,0,11,9,7,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246811 : Forces 13 101 12 [3,1,0,11,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342947⟩, True.intro⟩, step342948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342949 : Forces 13 101 13 [3,1,0,0,9,7,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step342950 : Forces 13 101 13 [3,1,12,0,9,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430951 : Forces 13 101 15 [3,1,0,12,9,7,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430952 : Forces 13 101 15 [3,1,14,12,9,7,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430953 : Forces 13 101 15 [3,1,0,12,9,7,11,6,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step400928 : Forces 13 101 14 [3,1,0,12,9,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342951 : Forces 13 101 13 [3,1,0,12,9,7,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400928
  decide +kernel

theorem step342952 : Forces 13 101 13 [3,1,0,0,9,7,11,6,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step246812 : Forces 13 101 12 [3,1,0,0,9,7,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342950⟩, step342951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246813 : Forces 13 101 12 [3,1,0,0,9,7,0,6,11,5,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161816 : Forces 13 101 11 [3,1,0,0,9,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step246809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246810⟩, step246811⟩, True.intro⟩, True.intro⟩, step246812⟩, True.intro⟩, step246813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96819 : Forces 13 101 10 [3,1,0,0,9,7,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161816
  decide +kernel

theorem step96820 : Forces 13 101 10 [3,1,0,0,0,7,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step96821 : Forces 13 101 10 [3,1,0,0,0,7,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step47174 : Forces 13 101 9 [3,1,0,0,0,7,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step96816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96817⟩, step96818⟩, step96819⟩, True.intro⟩, step96820⟩, True.intro⟩, step96821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20543 : Forces 13 101 8 [3,1,0,0,0,7,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step47168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47169⟩, step47170⟩, step47171⟩, True.intro⟩, step47172⟩, True.intro⟩, step47173⟩, True.intro⟩, step47174⟩, True.intro⟩
  decide +kernel

theorem step47175 : Forces 13 101 9 [3,1,0,0,0,0,7,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47176 : Forces 13 101 9 [3,1,8,0,0,0,7,6,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc98b5094a46962108)] ?_
  decide +kernel

theorem step96822 : Forces 13 101 10 [3,1,0,8,0,0,7,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96823 : Forces 13 101 10 [3,1,9,8,0,0,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step161817 : Forces 13 101 11 [3,1,0,8,9,0,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161818 : Forces 13 101 11 [3,1,10,8,9,0,7,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step161819 : Forces 13 101 11 [3,1,0,8,9,10,7,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step161820 : Forces 13 101 11 [3,1,0,8,9,0,7,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161821 : Forces 13 101 11 [3,1,0,8,9,0,7,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96824 : Forces 13 101 10 [3,1,0,8,9,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161818⟩, True.intro⟩, True.intro⟩, step161819⟩, True.intro⟩, True.intro⟩, step161820⟩, True.intro⟩, step161821⟩, True.intro⟩
  decide +kernel

theorem step161822 : Forces 13 101 11 [3,1,0,8,0,9,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161823 : Forces 13 101 11 [3,1,10,8,0,9,7,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step246814 : Forces 13 101 12 [3,1,0,8,10,9,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step246815 : Forces 13 101 12 [3,1,11,8,10,9,7,6,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step246816 : Forces 13 101 12 [3,1,0,8,10,9,7,6,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step246817 : Forces 13 101 12 [3,1,0,8,10,9,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step161824 : Forces 13 101 11 [3,1,0,8,10,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246816⟩, True.intro⟩, step246817⟩, True.intro⟩
  decide +kernel

theorem step161825 : Forces 13 101 11 [3,1,0,8,0,9,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246818 : Forces 13 101 12 [3,1,0,8,0,9,7,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step246819 : Forces 13 101 12 [3,1,11,8,0,9,7,6,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step430954 : Forces 13 101 15 [3,1,0,8,11,9,7,6,0,5,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430955 : Forces 13 101 15 [3,1,14,8,11,9,7,6,0,5,10,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430956 : Forces 13 101 15 [3,1,0,8,11,9,7,6,14,5,10,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step400929 : Forces 13 101 14 [3,1,0,8,11,9,7,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step430954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342953 : Forces 13 101 13 [3,1,0,8,11,9,7,6,0,5,10,2] [] Required := by
  refine advance 6 8 ?_ step400929
  decide +kernel

theorem step246820 : Forces 13 101 12 [3,1,0,8,11,9,7,6,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step342953
  decide +kernel

theorem step246821 : Forces 13 101 12 [3,1,0,8,0,9,7,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step161826 : Forces 13 101 11 [3,1,0,8,0,9,7,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step246818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246819⟩, True.intro⟩, step246820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96825 : Forces 13 101 10 [3,1,0,8,0,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161823⟩, True.intro⟩, step161824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161825⟩, True.intro⟩, step161826⟩, True.intro⟩
  decide +kernel

theorem step96826 : Forces 13 101 10 [3,1,0,8,0,0,7,6,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step161827 : Forces 13 101 11 [3,1,0,8,0,0,7,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step161828 : Forces 13 101 11 [3,1,10,8,0,0,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342954 : Forces 13 101 13 [3,1,0,8,10,0,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342955 : Forces 13 101 13 [3,1,12,8,10,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443967 : Forces 13 101 16 [3,1,0,8,10,12,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443968 : Forces 13 101 16 [3,1,15,8,10,12,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443969 : Forces 13 101 16 [3,1,0,8,10,12,7,6,15,5,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step430957 : Forces 13 101 15 [3,1,0,8,10,12,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step443967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400930 : Forces 13 101 14 [3,1,0,8,10,12,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430957
  decide +kernel

theorem step342956 : Forces 13 101 13 [3,1,0,8,10,12,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step400930
  decide +kernel

theorem step342957 : Forces 13 101 13 [3,1,0,8,10,0,7,6,12,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step246822 : Forces 13 101 12 [3,1,0,8,10,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342955⟩, True.intro⟩, True.intro⟩, step342956⟩, True.intro⟩, True.intro⟩, step342957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161829 : Forces 13 101 11 [3,1,0,8,10,0,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246822
  decide +kernel

theorem step342958 : Forces 13 101 13 [3,1,0,8,0,10,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342959 : Forces 13 101 13 [3,1,12,8,0,10,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443970 : Forces 13 101 16 [3,1,0,8,12,10,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443971 : Forces 13 101 16 [3,1,15,8,12,10,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443972 : Forces 13 101 16 [3,1,0,8,12,10,7,6,15,5,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step430958 : Forces 13 101 15 [3,1,0,8,12,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step443970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400931 : Forces 13 101 14 [3,1,0,8,12,10,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430958
  decide +kernel

theorem step342960 : Forces 13 101 13 [3,1,0,8,12,10,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step400931
  decide +kernel

theorem step342961 : Forces 13 101 13 [3,1,0,8,0,10,7,6,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246823 : Forces 13 101 12 [3,1,0,8,0,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342959⟩, True.intro⟩, step342960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161830 : Forces 13 101 11 [3,1,0,8,0,10,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246823
  decide +kernel

theorem step161831 : Forces 13 101 11 [3,1,0,8,0,0,7,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96827 : Forces 13 101 10 [3,1,0,8,0,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161828⟩, True.intro⟩, step161829⟩, step161830⟩, True.intro⟩, True.intro⟩, step161831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47177 : Forces 13 101 9 [3,1,0,8,0,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96823⟩, True.intro⟩, step96824⟩, step96825⟩, True.intro⟩, True.intro⟩, step96826⟩, True.intro⟩, step96827⟩, True.intro⟩
  decide +kernel

theorem step96828 : Forces 13 101 10 [3,1,0,0,8,0,7,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96829 : Forces 13 101 10 [3,1,9,0,8,0,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step161832 : Forces 13 101 11 [3,1,0,9,8,0,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161833 : Forces 13 101 11 [3,1,10,9,8,0,7,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step161834 : Forces 13 101 11 [3,1,0,9,8,10,7,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step161835 : Forces 13 101 11 [3,1,0,9,8,0,7,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161836 : Forces 13 101 11 [3,1,0,9,8,0,7,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96830 : Forces 13 101 10 [3,1,0,9,8,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161833⟩, True.intro⟩, True.intro⟩, step161834⟩, True.intro⟩, True.intro⟩, step161835⟩, True.intro⟩, step161836⟩, True.intro⟩
  decide +kernel

theorem step161837 : Forces 13 101 11 [3,1,0,0,8,9,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step161838 : Forces 13 101 11 [3,1,10,0,8,9,7,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41852082102),(1,p 0x3262d454a4a04a4e2c420c2104),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step246824 : Forces 13 101 12 [3,1,0,10,8,9,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step246825 : Forces 13 101 12 [3,1,11,10,8,9,7,6,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step246826 : Forces 13 101 12 [3,1,0,10,8,9,7,6,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step246827 : Forces 13 101 12 [3,1,0,10,8,9,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step161839 : Forces 13 101 11 [3,1,0,10,8,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246826⟩, True.intro⟩, step246827⟩, True.intro⟩
  decide +kernel

theorem step161840 : Forces 13 101 11 [3,1,0,0,8,9,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step161841 : Forces 13 101 11 [3,1,0,0,8,9,7,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96831 : Forces 13 101 10 [3,1,0,0,8,9,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161838⟩, step161839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161840⟩, True.intro⟩, step161841⟩, True.intro⟩
  decide +kernel

theorem step96832 : Forces 13 101 10 [3,1,0,0,8,0,7,6,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step161842 : Forces 13 101 11 [3,1,0,0,8,0,7,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step161843 : Forces 13 101 11 [3,1,10,0,8,0,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342962 : Forces 13 101 13 [3,1,0,10,8,0,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342963 : Forces 13 101 13 [3,1,12,10,8,0,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443973 : Forces 13 101 16 [3,1,0,10,8,12,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443974 : Forces 13 101 16 [3,1,15,10,8,12,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443975 : Forces 13 101 16 [3,1,0,10,8,12,7,6,15,5,9,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step430959 : Forces 13 101 15 [3,1,0,10,8,12,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step443973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400932 : Forces 13 101 14 [3,1,0,10,8,12,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430959
  decide +kernel

theorem step342964 : Forces 13 101 13 [3,1,0,10,8,12,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step400932
  decide +kernel

theorem step342965 : Forces 13 101 13 [3,1,0,10,8,0,7,6,12,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step246828 : Forces 13 101 12 [3,1,0,10,8,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342963⟩, True.intro⟩, True.intro⟩, step342964⟩, True.intro⟩, True.intro⟩, step342965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161844 : Forces 13 101 11 [3,1,0,10,8,0,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246828
  decide +kernel

theorem step342966 : Forces 13 101 13 [3,1,0,0,8,10,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step342967 : Forces 13 101 13 [3,1,12,0,8,10,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443976 : Forces 13 101 16 [3,1,0,12,8,10,7,6,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443977 : Forces 13 101 16 [3,1,15,12,8,10,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443978 : Forces 13 101 16 [3,1,0,12,8,10,7,6,15,5,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step430960 : Forces 13 101 15 [3,1,0,12,8,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step443976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400933 : Forces 13 101 14 [3,1,0,12,8,10,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430960
  decide +kernel

theorem step342968 : Forces 13 101 13 [3,1,0,12,8,10,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step400933
  decide +kernel

theorem step342969 : Forces 13 101 13 [3,1,0,0,8,10,7,6,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246829 : Forces 13 101 12 [3,1,0,0,8,10,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342967⟩, step342968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161845 : Forces 13 101 11 [3,1,0,0,8,10,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246829
  decide +kernel

theorem step161846 : Forces 13 101 11 [3,1,0,0,8,0,7,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96833 : Forces 13 101 10 [3,1,0,0,8,0,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161843⟩, step161844⟩, True.intro⟩, step161845⟩, True.intro⟩, True.intro⟩, step161846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47178 : Forces 13 101 9 [3,1,0,0,8,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96829⟩, step96830⟩, True.intro⟩, step96831⟩, True.intro⟩, True.intro⟩, step96832⟩, True.intro⟩, step96833⟩, True.intro⟩
  decide +kernel

theorem step96834 : Forces 13 101 10 [3,1,0,0,0,8,7,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96835 : Forces 13 101 10 [3,1,9,0,0,8,7,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step161847 : Forces 13 101 11 [3,1,0,9,0,8,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161848 : Forces 13 101 11 [3,1,10,9,0,8,7,6,0,5,0,2] [] Required := by
  refine priced 10004 [(541,p 0x19316a326250292714931118a40c51862882942),(270,p 0x19316a2a525025271a2948),(1081,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step246830 : Forces 13 101 12 [3,1,0,9,10,8,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step246831 : Forces 13 101 12 [3,1,11,9,10,8,7,6,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step246832 : Forces 13 101 12 [3,1,0,9,10,8,7,6,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step246833 : Forces 13 101 12 [3,1,0,9,10,8,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step161849 : Forces 13 101 11 [3,1,0,9,10,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246832⟩, True.intro⟩, step246833⟩, True.intro⟩
  decide +kernel

theorem step161850 : Forces 13 101 11 [3,1,0,9,0,8,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161851 : Forces 13 101 11 [3,1,0,9,0,8,7,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96836 : Forces 13 101 10 [3,1,0,9,0,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161848⟩, True.intro⟩, step161849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161850⟩, True.intro⟩, step161851⟩, True.intro⟩
  decide +kernel

theorem step161852 : Forces 13 101 11 [3,1,0,0,9,8,7,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step161853 : Forces 13 101 11 [3,1,10,0,9,8,7,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41852082102),(1,p 0x3262d454a4a04a4e2c420c2104),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step246834 : Forces 13 101 12 [3,1,0,10,9,8,7,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step246835 : Forces 13 101 12 [3,1,11,10,9,8,7,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step246836 : Forces 13 101 12 [3,1,0,10,9,8,7,6,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step246837 : Forces 13 101 12 [3,1,0,10,9,8,7,6,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step161854 : Forces 13 101 11 [3,1,0,10,9,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246836⟩, True.intro⟩, step246837⟩, True.intro⟩
  decide +kernel

theorem step161855 : Forces 13 101 11 [3,1,0,0,9,8,7,6,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161856 : Forces 13 101 11 [3,1,0,0,9,8,7,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96837 : Forces 13 101 10 [3,1,0,0,9,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161853⟩, step161854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161855⟩, True.intro⟩, step161856⟩, True.intro⟩
  decide +kernel

theorem step96838 : Forces 13 101 10 [3,1,0,0,0,8,7,6,9,5,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step161857 : Forces 13 101 11 [3,1,0,0,0,8,7,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step161858 : Forces 13 101 11 [3,1,10,0,0,8,7,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342970 : Forces 13 101 13 [3,1,0,10,0,8,7,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342971 : Forces 13 101 13 [3,1,12,10,0,8,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step450475 : Forces 13 101 18 [3,1,0,10,12,8,7,6,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450476 : Forces 13 101 18 [3,1,17,10,12,8,7,6,0,5,9,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step450477 : Forces 13 101 18 [3,1,0,10,12,8,7,6,17,5,9,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step449078 : Forces 13 101 17 [3,1,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step450475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443979 : Forces 13 101 16 [3,1,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step449078
  decide +kernel

theorem step430961 : Forces 13 101 15 [3,1,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step443979
  decide +kernel

theorem step400934 : Forces 13 101 14 [3,1,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step430961
  decide +kernel

theorem step342972 : Forces 13 101 13 [3,1,0,10,12,8,7,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step400934
  decide +kernel

theorem step342973 : Forces 13 101 13 [3,1,0,10,0,8,7,6,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step246838 : Forces 13 101 12 [3,1,0,10,0,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342971⟩, True.intro⟩, step342972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161859 : Forces 13 101 11 [3,1,0,10,0,8,7,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246838
  decide +kernel

theorem step161860 : Forces 13 101 11 [3,1,0,0,10,8,7,6,0,5,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step161861 : Forces 13 101 11 [3,1,0,0,0,8,7,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96839 : Forces 13 101 10 [3,1,0,0,0,8,7,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161858⟩, step161859⟩, step161860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47179 : Forces 13 101 9 [3,1,0,0,0,8,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96835⟩, step96836⟩, step96837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96838⟩, True.intro⟩, step96839⟩, True.intro⟩
  decide +kernel

theorem step47180 : Forces 13 101 9 [3,1,0,0,0,0,7,6,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step47181 : Forces 13 101 9 [3,1,0,0,0,0,7,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step20544 : Forces 13 101 8 [3,1,0,0,0,0,7,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step47175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47176⟩, step47177⟩, step47178⟩, step47179⟩, True.intro⟩, True.intro⟩, step47180⟩, True.intro⟩, step47181⟩, True.intro⟩
  decide +kernel

theorem step20545 : Forces 13 101 8 [3,1,0,0,0,0,0,6,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
