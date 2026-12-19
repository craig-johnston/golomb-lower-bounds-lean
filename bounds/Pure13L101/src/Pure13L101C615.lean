import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63839 : Forces 13 101 10 [1,4,0,0,7,0,0,3,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step63840 : Forces 13 101 10 [1,4,9,0,7,0,0,3,0,0,2,6] [] Required := by
  refine priced 9998 [(833,p 0x32c96941344831468c41852082902),(1667,p 0x2e99294113463142108)] ?_
  decide +kernel

theorem step63841 : Forces 13 101 10 [1,4,0,9,7,0,0,3,0,0,2,6] [] Required := by
  refine priced 10005 [(152,p 0x32c9894174c8314418834618830c2),(454,p 0x32c9894134c831439882c518828c2),(455,p 0x32c96941344831439882c518828c2),(303,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step117830 : Forces 13 101 11 [1,4,0,0,7,9,0,3,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step187891 : Forces 13 101 12 [1,4,10,0,7,9,0,3,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187892 : Forces 13 101 12 [1,4,10,11,7,9,0,3,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187893 : Forces 13 101 12 [1,4,10,0,7,9,11,3,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step187894 : Forces 13 101 12 [1,4,10,0,7,9,0,3,11,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step187895 : Forces 13 101 12 [1,4,10,0,7,9,0,3,0,11,2,6] [] Required := by
  refine priced 10000 [(769,p 0x64c4a0990730839468a41852082902),(1539,p 0x264a504473982908)] ?_
  decide +kernel

theorem step117831 : Forces 13 101 11 [1,4,10,0,7,9,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step187891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187892⟩, True.intro⟩, True.intro⟩, step187893⟩, True.intro⟩, step187894⟩, step187895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117832 : Forces 13 101 11 [1,4,0,10,7,9,0,3,0,0,2,6] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step117833 : Forces 13 101 11 [1,4,0,0,7,9,10,3,0,0,2,6] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117834 : Forces 13 101 11 [1,4,0,0,7,9,0,3,10,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e612728d2c518828c2)] ?_
  decide +kernel

theorem step187896 : Forces 13 101 12 [1,4,0,0,7,9,0,3,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step187897 : Forces 13 101 12 [1,4,11,0,7,9,0,3,0,10,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step187898 : Forces 13 101 12 [1,4,0,11,7,9,0,3,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step187899 : Forces 13 101 12 [1,4,0,0,7,9,11,3,0,10,2,6] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e252612929134518828c2),(3,p 0x992940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step187900 : Forces 13 101 12 [1,4,0,0,7,9,0,3,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step117835 : Forces 13 101 11 [1,4,0,0,7,9,0,3,0,10,2,6] [] Required := by
  refine splitGap ?_ step187896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187897⟩, step187898⟩, True.intro⟩, True.intro⟩, step187899⟩, True.intro⟩, step187900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63842 : Forces 13 101 10 [1,4,0,0,7,9,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step117830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117831⟩, step117832⟩, True.intro⟩, True.intro⟩, step117833⟩, True.intro⟩, step117834⟩, step117835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117836 : Forces 13 101 11 [1,4,0,0,7,0,9,3,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step187901 : Forces 13 101 12 [1,4,10,0,7,0,9,3,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187902 : Forces 13 101 12 [1,4,10,11,7,0,9,3,0,0,2,6] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step187903 : Forces 13 101 12 [1,4,10,0,7,11,9,3,0,0,2,6] [] Required := by
  refine priced 4 [(1,p 0x5d32528162106),(1,p 0x174c94a02108)] ?_
  decide +kernel

theorem step187904 : Forces 13 101 12 [1,4,10,0,7,0,9,3,11,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step187905 : Forces 13 101 12 [1,4,10,0,7,0,9,3,0,11,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x264a503c63142908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step117837 : Forces 13 101 11 [1,4,10,0,7,0,9,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step187901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187902⟩, True.intro⟩, step187903⟩, True.intro⟩, True.intro⟩, step187904⟩, step187905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117838 : Forces 13 101 11 [1,4,0,10,7,0,9,3,0,0,2,6] [] Required := by
  refine priced 10003 [(351,p 0x1964c4a05a4e4c8314418834518828c2),(702,p 0x1964b4a04a4e44831439882c518828c2),(175,p 0x324a523c631418c6)] ?_
  decide +kernel

theorem step117839 : Forces 13 101 11 [1,4,0,0,7,10,9,3,0,0,2,6] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117840 : Forces 13 101 11 [1,4,0,0,7,0,9,3,10,0,2,6] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117841 : Forces 13 101 11 [1,4,0,0,7,0,9,3,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63843 : Forces 13 101 10 [1,4,0,0,7,0,9,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step117836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117837⟩, step117838⟩, True.intro⟩, step117839⟩, True.intro⟩, True.intro⟩, step117840⟩, step117841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63844 : Forces 13 101 10 [1,4,0,0,7,0,0,3,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step117842 : Forces 13 101 11 [1,4,0,0,7,0,0,3,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step117843 : Forces 13 101 11 [1,4,10,0,7,0,0,3,0,9,2,6] [] Required := by
  refine priced 9999 [(714,p 0xc98941544831468a41852082902),(1429,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step117844 : Forces 13 101 11 [1,4,0,10,7,0,0,3,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step117845 : Forces 13 101 11 [1,4,0,0,7,10,0,3,0,9,2,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step117846 : Forces 13 101 11 [1,4,0,0,7,0,10,3,0,9,2,6] [] Required := by
  refine priced 9999 [(238,p 0xc98940b49c99062912c518828c2),(476,p 0xc98940a49c890628d2c518828c2),(1191,p 0x4c94a078c628b1c318818c2),(714,p 0x63182108)] ?_
  decide +kernel

theorem step117847 : Forces 13 101 11 [1,4,0,0,7,0,0,3,10,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step63845 : Forces 13 101 10 [1,4,0,0,7,0,0,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step117842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117843⟩, step117844⟩, True.intro⟩, step117845⟩, step117846⟩, True.intro⟩, step117847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30112 : Forces 13 101 9 [1,4,0,0,7,0,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step63839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63840⟩, step63841⟩, True.intro⟩, step63842⟩, step63843⟩, True.intro⟩, step63844⟩, step63845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13862 : Forces 13 101 8 [1,4,0,0,7,0,0,3,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step30112
  decide +kernel

theorem step63846 : Forces 13 101 10 [1,4,0,0,0,7,0,3,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117848 : Forces 13 101 11 [1,4,9,0,0,7,0,3,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step117849 : Forces 13 101 11 [1,4,9,10,0,7,0,3,0,0,2,6] [] Required := by
  refine priced 9999 [(612,p 0x1964c4a0992731118a40c51852882942),(204,p 0x32992941320e61a2948),(613,p 0x3299294111ce61a2948),(204,p 0x2e99294111ce61a2948),(816,p 0x2e992940839c294a)] ?_
  decide +kernel

theorem step117850 : Forces 13 101 11 [1,4,9,0,10,7,0,3,0,0,2,6] [] Required := by
  refine priced 10004 [(455,p 0x1964c4a0992730839468c41862083102),(454,p 0xca64a5044839858841842082102),(2273,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step117851 : Forces 13 101 11 [1,4,9,0,0,7,10,3,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step117852 : Forces 13 101 11 [1,4,9,0,0,7,0,3,10,0,2,6] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step117853 : Forces 13 101 11 [1,4,9,0,0,7,0,3,0,10,2,6] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step63847 : Forces 13 101 10 [1,4,9,0,0,7,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step117848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117849⟩, step117850⟩, True.intro⟩, step117851⟩, True.intro⟩, step117852⟩, step117853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117854 : Forces 13 101 11 [1,4,0,9,0,7,0,3,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117855 : Forces 13 101 11 [1,4,10,9,0,7,0,3,0,0,2,6] [] Required := by
  refine priced 10002 [(684,p 0x1964c4a0992731118a40a51852882942),(85,p 0x32b94941320e61a2948),(257,p 0x32992941320e61a2948),(683,p 0x3299294111ce61a2948),(257,p 0x2e99294111ce61a2948)] ?_
  decide +kernel

theorem step117856 : Forces 13 101 11 [1,4,0,9,10,7,0,3,0,0,2,6] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step187906 : Forces 13 101 12 [1,4,0,9,0,7,10,3,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187907 : Forces 13 101 12 [1,4,11,9,0,7,10,3,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step187908 : Forces 13 101 12 [1,4,0,9,11,7,10,3,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step187909 : Forces 13 101 12 [1,4,0,9,0,7,10,3,11,0,2,6] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520628e2d4626414834618830c2),(555,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step187910 : Forces 13 101 12 [1,4,0,9,0,7,10,3,0,11,2,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117857 : Forces 13 101 11 [1,4,0,9,0,7,10,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step187906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187907⟩, True.intro⟩, step187908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187909⟩, step187910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117858 : Forces 13 101 11 [1,4,0,9,0,7,0,3,10,0,2,6] [] Required := by
  refine priced 82 [(1,p 0x19314918a41724e626414834618830c2),(4,p 0x19314918a41324e62231482c518828c2),(4,p 0x19314916a41324e62231482c418820c2),(1,p 0x18a51320e61a294824418820c2)] ?_
  decide +kernel

theorem step187911 : Forces 13 101 12 [1,4,0,9,0,7,0,3,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187912 : Forces 13 101 12 [1,4,11,9,0,7,0,3,0,10,2,6] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step187913 : Forces 13 101 12 [1,4,0,9,11,7,0,3,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step187914 : Forces 13 101 12 [1,4,0,9,0,7,11,3,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step187915 : Forces 13 101 12 [1,4,0,9,0,7,0,3,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117859 : Forces 13 101 11 [1,4,0,9,0,7,0,3,0,10,2,6] [] Required := by
  refine splitGap ?_ step187911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187912⟩, True.intro⟩, step187913⟩, True.intro⟩, step187914⟩, True.intro⟩, step187915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63848 : Forces 13 101 10 [1,4,0,9,0,7,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step117854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117855⟩, True.intro⟩, step117856⟩, True.intro⟩, step117857⟩, True.intro⟩, step117858⟩, step117859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117860 : Forces 13 101 11 [1,4,0,0,9,7,0,3,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step187916 : Forces 13 101 12 [1,4,10,0,9,7,0,3,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187917 : Forces 13 101 12 [1,4,10,11,9,7,0,3,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187918 : Forces 13 101 12 [1,4,10,0,9,7,11,3,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step187919 : Forces 13 101 12 [1,4,10,0,9,7,0,3,11,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step187920 : Forces 13 101 12 [1,4,10,0,9,7,0,3,0,11,2,6] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step117861 : Forces 13 101 11 [1,4,10,0,9,7,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step187916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187917⟩, True.intro⟩, True.intro⟩, step187918⟩, True.intro⟩, step187919⟩, step187920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117862 : Forces 13 101 11 [1,4,0,10,9,7,0,3,0,0,2,6] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step117863 : Forces 13 101 11 [1,4,0,0,9,7,10,3,0,0,2,6] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117864 : Forces 13 101 11 [1,4,0,0,9,7,0,3,10,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e612728d2c518828c2)] ?_
  decide +kernel

theorem step187921 : Forces 13 101 12 [1,4,0,0,9,7,0,3,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step187922 : Forces 13 101 12 [1,4,11,0,9,7,0,3,0,10,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step361386 : Forces 13 101 14 [1,4,0,11,9,7,0,3,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361387 : Forces 13 101 14 [1,4,13,11,9,7,0,3,0,10,2,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step361388 : Forces 13 101 14 [1,4,0,11,9,7,13,3,0,10,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step361389 : Forces 13 101 14 [1,4,0,11,9,7,0,3,13,10,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step275825 : Forces 13 101 13 [1,4,0,11,9,7,0,3,0,10,2,6] [] Required := by
  refine splitGap ?_ step361386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361388⟩, True.intro⟩, step361389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187923 : Forces 13 101 12 [1,4,0,11,9,7,0,3,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step275825
  decide +kernel

theorem step187924 : Forces 13 101 12 [1,4,0,0,9,7,11,3,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step187925 : Forces 13 101 12 [1,4,0,0,9,7,0,3,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step117865 : Forces 13 101 11 [1,4,0,0,9,7,0,3,0,10,2,6] [] Required := by
  refine splitGap ?_ step187921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187922⟩, step187923⟩, True.intro⟩, True.intro⟩, step187924⟩, True.intro⟩, step187925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63849 : Forces 13 101 10 [1,4,0,0,9,7,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step117860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117861⟩, step117862⟩, True.intro⟩, True.intro⟩, step117863⟩, True.intro⟩, step117864⟩, step117865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63850 : Forces 13 101 10 [1,4,0,0,0,7,9,3,0,0,2,6] [] Required := by
  refine priced 10000 [(333,p 0x32c98940c49c5a4c4d134618830c2),(334,p 0x32b96940949c4a4c44d24418820c2),(1000,p 0xca64a5034b24318818c2)] ?_
  decide +kernel

theorem step63851 : Forces 13 101 10 [1,4,0,0,0,7,0,3,9,0,2,6] [] Required := by
  refine priced 10003 [(111,p 0x32629231482e49cc4cf34618830c2),(778,p 0x32629231482649cc44d2c518828c2),(167,p 0x3262922d482649cc44d24418820c2),(222,p 0x2d4a2641cc3491c318818c2)] ?_
  decide +kernel

theorem step117866 : Forces 13 101 11 [1,4,0,0,0,7,0,3,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117867 : Forces 13 101 11 [1,4,10,0,0,7,0,3,0,9,2,6] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step275826 : Forces 13 101 13 [1,4,0,10,0,7,0,3,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275827 : Forces 13 101 13 [1,4,12,10,0,7,0,3,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step361390 : Forces 13 101 14 [1,4,0,10,12,7,0,3,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361391 : Forces 13 101 14 [1,4,13,10,12,7,0,3,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step410127 : Forces 13 101 15 [1,4,0,10,12,7,13,3,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410128 : Forces 13 101 15 [1,4,14,10,12,7,13,3,0,9,2,6] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step410129 : Forces 13 101 15 [1,4,0,10,12,7,13,3,14,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step361392 : Forces 13 101 14 [1,4,0,10,12,7,13,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step410127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361393 : Forces 13 101 14 [1,4,0,10,12,7,0,3,13,9,2,6] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step275828 : Forces 13 101 13 [1,4,0,10,12,7,0,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step361390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361392⟩, True.intro⟩, step361393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361394 : Forces 13 101 14 [1,4,0,10,0,7,12,3,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361395 : Forces 13 101 14 [1,4,13,10,0,7,12,3,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step410130 : Forces 13 101 15 [1,4,0,10,13,7,12,3,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410131 : Forces 13 101 15 [1,4,14,10,13,7,12,3,0,9,2,6] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step410132 : Forces 13 101 15 [1,4,0,10,13,7,12,3,14,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step361396 : Forces 13 101 14 [1,4,0,10,13,7,12,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step410130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361397 : Forces 13 101 14 [1,4,0,10,0,7,12,3,13,9,2,6] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step275829 : Forces 13 101 13 [1,4,0,10,0,7,12,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step361394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361395⟩, True.intro⟩, step361396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275830 : Forces 13 101 13 [1,4,0,10,0,7,0,3,12,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187926 : Forces 13 101 12 [1,4,0,10,0,7,0,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step275826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275827⟩, True.intro⟩, step275828⟩, True.intro⟩, step275829⟩, True.intro⟩, step275830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117868 : Forces 13 101 11 [1,4,0,10,0,7,0,3,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step187926
  decide +kernel

theorem step117869 : Forces 13 101 11 [1,4,0,0,10,7,0,3,0,9,2,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step117870 : Forces 13 101 11 [1,4,0,0,0,7,10,3,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step117871 : Forces 13 101 11 [1,4,0,0,0,7,0,3,10,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step63852 : Forces 13 101 10 [1,4,0,0,0,7,0,3,0,9,2,6] [] Required := by
  refine splitGap ?_ step117866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117867⟩, step117868⟩, step117869⟩, True.intro⟩, step117870⟩, True.intro⟩, step117871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30113 : Forces 13 101 9 [1,4,0,0,0,7,0,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step63846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63847⟩, step63848⟩, step63849⟩, True.intro⟩, step63850⟩, True.intro⟩, step63851⟩, step63852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13863 : Forces 13 101 8 [1,4,0,0,0,7,0,3,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step30113
  decide +kernel

theorem step63853 : Forces 13 101 10 [1,4,0,0,0,0,7,3,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step63854 : Forces 13 101 10 [1,4,9,0,0,0,7,3,0,0,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x6494a46962108),(6667,p 0x94a46962108)] ?_
  decide +kernel

theorem step63855 : Forces 13 101 10 [1,4,0,9,0,0,7,3,0,0,2,6] [] Required := by
  refine priced 10001 [(714,p 0x32c98940b49c9a241482c518828c2),(715,p 0x194c94a089a294824418818c2)] ?_
  decide +kernel

theorem step187927 : Forces 13 101 12 [1,4,0,0,9,0,7,3,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step275831 : Forces 13 101 13 [1,4,11,0,9,0,7,3,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step361398 : Forces 13 101 14 [1,4,11,12,9,0,7,3,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361399 : Forces 13 101 14 [1,4,11,12,9,13,7,3,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step361400 : Forces 13 101 14 [1,4,11,12,9,0,7,3,13,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step361401 : Forces 13 101 14 [1,4,11,12,9,0,7,3,0,13,2,6] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step275832 : Forces 13 101 13 [1,4,11,12,9,0,7,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step361398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361399⟩, True.intro⟩, True.intro⟩, step361400⟩, step361401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275833 : Forces 13 101 13 [1,4,11,0,9,12,7,3,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step275834 : Forces 13 101 13 [1,4,11,0,9,0,7,3,12,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step275835 : Forces 13 101 13 [1,4,11,0,9,0,7,3,0,12,2,6] [] Required := by
  refine priced 4 [(1,p 0x264a503c63142908),(1,p 0x99294063182108)] ?_
  decide +kernel

theorem step187928 : Forces 13 101 12 [1,4,11,0,9,0,7,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step275831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275832⟩, True.intro⟩, step275833⟩, True.intro⟩, True.intro⟩, step275834⟩, step275835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187929 : Forces 13 101 12 [1,4,0,11,9,0,7,3,0,0,2,6] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a05a4e4c831441882c518828c2),(715,p 0x653252822318a24318818c2)] ?_
  decide +kernel

theorem step187930 : Forces 13 101 12 [1,4,0,0,9,11,7,3,0,0,2,6] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a05a4e252612929134518828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187931 : Forces 13 101 12 [1,4,0,0,9,0,7,3,11,0,2,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step187932 : Forces 13 101 12 [1,4,0,0,9,0,7,3,0,11,2,6] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c99062912c518828c2),(666,p 0x4c94a078c628b1c318818c2),(1334,p 0x18c61218c6)] ?_
  decide +kernel

theorem step117872 : Forces 13 101 11 [1,4,0,0,9,0,7,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step187927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187928⟩, step187929⟩, True.intro⟩, step187930⟩, True.intro⟩, True.intro⟩, step187931⟩, step187932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63856 : Forces 13 101 10 [1,4,0,0,9,0,7,3,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step117872
  decide +kernel

theorem step63857 : Forces 13 101 10 [1,4,0,0,0,9,7,3,0,0,2,6] [] Required := by
  refine priced 10000 [(333,p 0x32c98940c49c5a4c4d134618830c2),(334,p 0x32b96940949c4a4c44d24418820c2),(1000,p 0xca64a5034b24318818c2)] ?_
  decide +kernel

theorem step63858 : Forces 13 101 10 [1,4,0,0,0,0,7,3,9,0,2,6] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step63859 : Forces 13 101 10 [1,4,0,0,0,0,7,3,0,9,2,6] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(1111,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step30114 : Forces 13 101 9 [1,4,0,0,0,0,7,3,0,0,2,6] [] Required := by
  refine splitGap ?_ step63853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63854⟩, step63855⟩, step63856⟩, step63857⟩, True.intro⟩, True.intro⟩, step63858⟩, step63859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13864 : Forces 13 101 8 [1,4,0,0,0,0,7,3,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step30114
  decide +kernel

theorem step13865 : Forces 13 101 8 [1,4,0,0,0,0,0,3,7,0,2,6] [] Required := by
  refine priced 10003 [(249,p 0x64c52462905d34cf34518828c2),(712,p 0x64c52462904d344d2c518828c2),(107,p 0x64c5245a904d344b24418820c2),(71,p 0x44f2c91c318818c2),(249,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step13866 : Forces 13 101 8 [1,4,0,0,0,0,0,3,0,7,2,6] [] Required := by
  refine priced 10001 [(556,p 0x325a504d144d2c418820c2),(555,p 0x325a504d13cd2c418820c2),(556,p 0x264a5044f34b1c318818c2),(555,p 0x89a59218c6),(556,p 0x6962108)] ?_
  decide +kernel

theorem step880 : Forces 13 101 5 [1,0,4,0,0,0,0,3,0,0,2,0] [] Required := by
  refine priced 10000 [(597,p 0x64c62ccb2625055344d1883162882),(149,p 0x64c62ccb262504d344d1883162882),(75,p 0x64c62cca64a504d13cb1483122082),(373,p 0x64c62cca64a5045134b10830e1882),(75,p 0x64c62cca64a5044f34b10830e1882),(373,p 0x64c62cca64a5044f34910830e1882),(74,p 0x64c62c4a5244d14a50e1882)] ?_
  decide +kernel

theorem step2698 : Forces 13 101 6 [1,0,0,4,0,0,0,3,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504d34472905962882),(1,p 0x64c62ccb24a504d13c62904922082),(1,p 0x64c62cca64a5044f34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2699 : Forces 13 101 6 [1,5,0,4,0,0,0,3,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665931282e9a2414834518828c2),(117,p 0x3263166592d282689e39482c518820c2),(118,p 0x32631665925282689e39482c418820c2),(118,p 0x32631665925282689e314824418820c2),(117,p 0x32631665925282289e314824418820c2),(353,p 0x32631665725282289a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2700 : Forces 13 101 6 [1,0,5,4,0,0,0,3,0,0,2,0] [] Required := by
  refine priced 10001 [(411,p 0x32631665931282a9a2314818a3162882),(222,p 0x3263166593128269a2314818a3162882),(126,p 0x3263166592d28268a2314814a3162882),(159,p 0x3263166572928268a2294814a3162882),(601,p 0x64c62cca64a5045118a50e1882),(32,p 0x64c62cca64a5044d14a50e1882),(31,p 0x19318b2a4a5244d14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2701 : Forces 13 101 6 [1,0,0,4,5,0,0,3,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665931282e99062883106962882),(117,p 0x3263166592d282688e62873105962082),(118,p 0x32631665925282688e62873105922082),(118,p 0x32631665925282688e62863104922082),(117,p 0x32631665925282288e62863104922082),(353,p 0x32631665725282288c62863104922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2702 : Forces 13 101 6 [1,0,0,4,0,5,0,3,0,0,2,0] [] Required := by
  refine priced 10004 [(500,p 0x32631665931282e59cc44829069a3082),(56,p 0x32631665931282649cc44829069a3082),(222,p 0x3263166592d282641cc3462904922082),(333,p 0x32631665325282241cc3462904922082),(111,p 0x3263162d4a0a1082),(445,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2703 : Forces 13 101 6 [1,0,0,4,0,0,5,3,0,0,2,0] [] Required := by
  refine priced 10001 [(471,p 0x32631665931281693934482906962882),(117,p 0x3263166592d281293913c72905962082),(118,p 0x32631665925281293913c72905922082),(118,p 0x32631665925281293913c62904922082),(117,p 0x19318b32c9294113c62904922082),(353,p 0x19318b32b9294113462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2704 : Forces 13 101 6 [1,0,0,4,0,0,0,3,5,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631664c52462905d34482906962882),(117,p 0x32631664c5245a904d13c72905962082),(118,p 0x19318b3262924d13c72905922082),(118,p 0x19318b3262924d13c62904922082),(117,p 0x19318b3262924513c62904922082),(353,p 0x19318b325a924513462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2705 : Forces 13 101 6 [1,0,0,4,0,0,0,3,0,5,2,0] [] Required := by
  refine priced 10002 [(471,p 0x326316318a3262505d34482906962882),(117,p 0x326316318a325a504d13c72905962082),(118,p 0x326316318a324a504d13c72905922082),(118,p 0x326316318a324a504d13c62904922082),(117,p 0x326316318a324a504513c62904922082),(353,p 0x326316318a2e4a504513462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step6632 : Forces 13 101 7 [1,0,0,4,0,0,0,3,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step6633 : Forces 13 101 7 [1,6,0,4,0,0,0,3,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6634 : Forces 13 101 7 [1,0,6,4,0,0,0,3,0,0,2,5] [] Required := by
  refine priced 10002 [(98,p 0x659312832ba2414820a31a3082),(98,p 0x6593128329a2414818a3162882),(196,p 0x6593128268a2314818a3122082),(981,p 0x65529282689a314814a3122082),(196,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step6635 : Forces 13 101 7 [1,0,0,4,6,0,0,3,0,0,2,5] [] Required := by
  refine priced 10003 [(123,p 0x65931282e990628831069a3082),(554,p 0x65931282e99062883106962882),(92,p 0x65931282699062873106962882),(123,p 0x6592d282289062873106962882),(93,p 0x1925292268c62863105962882)] ?_
  decide +kernel

theorem step6636 : Forces 13 101 7 [1,0,0,4,0,6,0,3,0,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x65931282e49cc4482906962882),(1,p 0x65725282241cc3462904922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step6637 : Forces 13 101 7 [1,0,0,4,0,0,6,3,0,0,2,5] [] Required := by
  refine priced 10000 [(714,p 0x65931281693934482906962882),(715,p 0x3299294112c529048e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step6638 : Forces 13 101 7 [1,0,0,4,0,0,0,3,6,0,2,5] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x44631848a1082),(111,p 0x1118c60a1082),(223,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6639 : Forces 13 101 7 [1,0,0,4,0,0,0,3,0,6,2,5] [] Required := by
  refine priced 10005 [(245,p 0x3262506554482906962882),(353,p 0x3262505514482906962882),(435,p 0x325a504513462905922082),(326,p 0x3cd2c529038a1082),(652,p 0x3c631838a1082),(326,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step2706 : Forces 13 101 6 [1,0,0,4,0,0,0,3,0,0,2,5] [] Required := by
  refine splitGap ?_ step6632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6633⟩, step6634⟩, True.intro⟩, step6635⟩, step6636⟩, step6637⟩, True.intro⟩, step6638⟩, step6639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step881 : Forces 13 101 5 [1,0,0,4,0,0,0,3,0,0,2,0] [] Required := by
  refine splitGap ?_ step2698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2699⟩, step2700⟩, True.intro⟩, step2701⟩, step2702⟩, step2703⟩, True.intro⟩, step2704⟩, step2705⟩, True.intro⟩, step2706⟩
  decide +kernel

end Pure13L101
