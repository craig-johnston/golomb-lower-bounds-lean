import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47863 : Forces 13 101 9 [4,1,0,0,7,0,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47864 : Forces 13 101 9 [4,1,8,0,7,0,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941544831468c41862082902),(834,p 0x19316a1494913c63142108)] ?_
  decide +kernel

theorem step47865 : Forces 13 101 9 [4,1,0,8,7,0,0,6,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step97937 : Forces 13 101 10 [4,1,0,0,7,8,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97938 : Forces 13 101 10 [4,1,9,0,7,8,0,6,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839468c41862082902),(1,p 0x19316a2a525044839839ca2c420c2104),(1,p 0x19316a12948839c2108)] ?_
  decide +kernel

theorem step97939 : Forces 13 101 10 [4,1,0,9,7,8,0,6,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97940 : Forces 13 101 10 [4,1,0,0,7,8,9,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step97941 : Forces 13 101 10 [4,1,0,0,7,8,0,6,9,3,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step163892 : Forces 13 101 11 [4,1,0,0,7,8,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163893 : Forces 13 101 11 [4,1,10,0,7,8,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163894 : Forces 13 101 11 [4,1,0,10,7,8,0,6,0,3,9,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step163895 : Forces 13 101 11 [4,1,0,0,7,8,10,6,0,3,9,2] [] Required := by
  refine priced 5 [(1,p 0xa94940b1c318818c2),(1,p 0x94a458e18c4),(1,p 0x2108)] ?_
  decide +kernel

theorem step163896 : Forces 13 101 11 [4,1,0,0,7,8,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step97942 : Forces 13 101 10 [4,1,0,0,7,8,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step163892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163893⟩, step163894⟩, True.intro⟩, True.intro⟩, step163895⟩, True.intro⟩, step163896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47866 : Forces 13 101 9 [4,1,0,0,7,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97938⟩, step97939⟩, True.intro⟩, True.intro⟩, step97940⟩, True.intro⟩, step97941⟩, True.intro⟩, step97942⟩, True.intro⟩
  decide +kernel

theorem step97943 : Forces 13 101 10 [4,1,0,0,7,0,8,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97944 : Forces 13 101 10 [4,1,9,0,7,0,8,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step97945 : Forces 13 101 10 [4,1,0,9,7,0,8,6,0,3,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97946 : Forces 13 101 10 [4,1,0,0,7,9,8,6,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97947 : Forces 13 101 10 [4,1,0,0,7,0,8,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step97948 : Forces 13 101 10 [4,1,0,0,7,0,8,6,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step47867 : Forces 13 101 9 [4,1,0,0,7,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97944⟩, step97945⟩, True.intro⟩, step97946⟩, True.intro⟩, True.intro⟩, step97947⟩, True.intro⟩, step97948⟩, True.intro⟩
  decide +kernel

theorem step47868 : Forces 13 101 9 [4,1,0,0,7,0,0,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97949 : Forces 13 101 10 [4,1,0,0,7,0,0,6,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97950 : Forces 13 101 10 [4,1,9,0,7,0,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97951 : Forces 13 101 10 [4,1,0,9,7,0,0,6,0,3,8,2] [] Required := by
  refine priced 20 [(1,p 0xc989415448314418834618828c2),(1,p 0xc98941544831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step347730 : Forces 13 101 13 [4,1,0,0,7,9,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step347731 : Forces 13 101 13 [4,1,12,0,7,9,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step431727 : Forces 13 101 15 [4,1,0,12,7,9,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step431728 : Forces 13 101 15 [4,1,14,12,7,9,0,6,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step444352 : Forces 13 101 16 [4,1,0,12,7,9,14,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444353 : Forces 13 101 16 [4,1,15,12,7,9,14,6,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step444354 : Forces 13 101 16 [4,1,0,12,7,9,14,6,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step431729 : Forces 13 101 15 [4,1,0,12,7,9,14,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step444352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431730 : Forces 13 101 15 [4,1,0,12,7,9,0,6,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step403146 : Forces 13 101 14 [4,1,0,12,7,9,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step431727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431729⟩, True.intro⟩, step431730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347732 : Forces 13 101 13 [4,1,0,12,7,9,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step403146
  decide +kernel

theorem step347733 : Forces 13 101 13 [4,1,0,0,7,9,12,6,0,3,8,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step347734 : Forces 13 101 13 [4,1,0,0,7,9,0,6,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step250877 : Forces 13 101 12 [4,1,0,0,7,9,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step347730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347731⟩, step347732⟩, True.intro⟩, True.intro⟩, step347733⟩, True.intro⟩, step347734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163897 : Forces 13 101 11 [4,1,0,0,7,9,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step250877
  decide +kernel

theorem step97952 : Forces 13 101 10 [4,1,0,0,7,9,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step163897
  decide +kernel

theorem step97953 : Forces 13 101 10 [4,1,0,0,7,0,9,6,0,3,8,2] [] Required := by
  refine priced 9999 [(119,p 0xc98940c49ca9062912c518828c2),(595,p 0xc98940a49c890628f2c518828c2),(1191,p 0xa4a478c628b1c318818c2),(357,p 0x63182108)] ?_
  decide +kernel

theorem step97954 : Forces 13 101 10 [4,1,0,0,7,0,0,6,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step47869 : Forces 13 101 9 [4,1,0,0,7,0,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step97949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97950⟩, step97951⟩, True.intro⟩, step97952⟩, step97953⟩, True.intro⟩, step97954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20892 : Forces 13 101 8 [4,1,0,0,7,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step47863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47864⟩, step47865⟩, True.intro⟩, step47866⟩, step47867⟩, True.intro⟩, step47868⟩, True.intro⟩, step47869⟩, True.intro⟩
  decide +kernel

theorem step47870 : Forces 13 101 9 [4,1,0,0,0,7,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47871 : Forces 13 101 9 [4,1,8,0,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step97955 : Forces 13 101 10 [4,1,0,8,0,7,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97956 : Forces 13 101 10 [4,1,9,8,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97957 : Forces 13 101 10 [4,1,0,8,9,7,0,6,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step163898 : Forces 13 101 11 [4,1,0,8,0,7,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163899 : Forces 13 101 11 [4,1,10,8,0,7,9,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163900 : Forces 13 101 11 [4,1,0,8,10,7,9,6,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163901 : Forces 13 101 11 [4,1,0,8,0,7,9,6,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step163902 : Forces 13 101 11 [4,1,0,8,0,7,9,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97958 : Forces 13 101 10 [4,1,0,8,0,7,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step163898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163899⟩, True.intro⟩, step163900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163901⟩, True.intro⟩, step163902⟩, True.intro⟩
  decide +kernel

theorem step97959 : Forces 13 101 10 [4,1,0,8,0,7,0,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163903 : Forces 13 101 11 [4,1,0,8,0,7,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163904 : Forces 13 101 11 [4,1,10,8,0,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step403147 : Forces 13 101 14 [4,1,0,8,10,7,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403148 : Forces 13 101 14 [4,1,13,8,10,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step444355 : Forces 13 101 16 [4,1,0,8,10,7,13,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444356 : Forces 13 101 16 [4,1,15,8,10,7,13,6,0,3,9,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step444357 : Forces 13 101 16 [4,1,0,8,10,7,13,6,15,3,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step431731 : Forces 13 101 15 [4,1,0,8,10,7,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step444355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403149 : Forces 13 101 14 [4,1,0,8,10,7,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431731
  decide +kernel

theorem step403150 : Forces 13 101 14 [4,1,0,8,10,7,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step347735 : Forces 13 101 13 [4,1,0,8,10,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step403147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403149⟩, True.intro⟩, step403150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250878 : Forces 13 101 12 [4,1,0,8,10,7,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347735
  decide +kernel

theorem step163905 : Forces 13 101 11 [4,1,0,8,10,7,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250878
  decide +kernel

theorem step403151 : Forces 13 101 14 [4,1,0,8,0,7,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403152 : Forces 13 101 14 [4,1,13,8,0,7,10,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step444358 : Forces 13 101 16 [4,1,0,8,13,7,10,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444359 : Forces 13 101 16 [4,1,15,8,13,7,10,6,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step444360 : Forces 13 101 16 [4,1,0,8,13,7,10,6,15,3,9,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step431732 : Forces 13 101 15 [4,1,0,8,13,7,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step444358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403153 : Forces 13 101 14 [4,1,0,8,13,7,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431732
  decide +kernel

theorem step403154 : Forces 13 101 14 [4,1,0,8,0,7,10,6,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step347736 : Forces 13 101 13 [4,1,0,8,0,7,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step403151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403152⟩, True.intro⟩, step403153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250879 : Forces 13 101 12 [4,1,0,8,0,7,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347736
  decide +kernel

theorem step163906 : Forces 13 101 11 [4,1,0,8,0,7,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250879
  decide +kernel

theorem step163907 : Forces 13 101 11 [4,1,0,8,0,7,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97960 : Forces 13 101 10 [4,1,0,8,0,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step163903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163904⟩, True.intro⟩, step163905⟩, True.intro⟩, step163906⟩, True.intro⟩, step163907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47872 : Forces 13 101 9 [4,1,0,8,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97956⟩, True.intro⟩, step97957⟩, True.intro⟩, step97958⟩, True.intro⟩, step97959⟩, True.intro⟩, step97960⟩, True.intro⟩
  decide +kernel

theorem step97961 : Forces 13 101 10 [4,1,0,0,8,7,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97962 : Forces 13 101 10 [4,1,9,0,8,7,0,6,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839468c41862082902),(1,p 0x19316a2a525044839839ca2c420c2104),(1,p 0x19316a12948839c2108)] ?_
  decide +kernel

theorem step97963 : Forces 13 101 10 [4,1,0,9,8,7,0,6,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97964 : Forces 13 101 10 [4,1,0,0,8,7,9,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step97965 : Forces 13 101 10 [4,1,0,0,8,7,0,6,9,3,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step163908 : Forces 13 101 11 [4,1,0,0,8,7,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163909 : Forces 13 101 11 [4,1,10,0,8,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step403155 : Forces 13 101 14 [4,1,0,10,8,7,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403156 : Forces 13 101 14 [4,1,13,10,8,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step449174 : Forces 13 101 17 [4,1,0,10,8,7,13,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449175 : Forces 13 101 17 [4,1,16,10,8,7,13,6,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step449176 : Forces 13 101 17 [4,1,0,10,8,7,13,6,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step444361 : Forces 13 101 16 [4,1,0,10,8,7,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step449174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431733 : Forces 13 101 15 [4,1,0,10,8,7,13,6,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step444361
  decide +kernel

theorem step403157 : Forces 13 101 14 [4,1,0,10,8,7,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431733
  decide +kernel

theorem step403158 : Forces 13 101 14 [4,1,0,10,8,7,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step347737 : Forces 13 101 13 [4,1,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step403155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403157⟩, True.intro⟩, step403158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250880 : Forces 13 101 12 [4,1,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347737
  decide +kernel

theorem step163910 : Forces 13 101 11 [4,1,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250880
  decide +kernel

theorem step163911 : Forces 13 101 11 [4,1,0,0,8,7,10,6,0,3,9,2] [] Required := by
  refine priced 5 [(1,p 0xa94940b1c318818c2),(1,p 0x94a458e18c4),(1,p 0x2108)] ?_
  decide +kernel

theorem step163912 : Forces 13 101 11 [4,1,0,0,8,7,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step97966 : Forces 13 101 10 [4,1,0,0,8,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step163908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163909⟩, step163910⟩, True.intro⟩, True.intro⟩, step163911⟩, True.intro⟩, step163912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47873 : Forces 13 101 9 [4,1,0,0,8,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97962⟩, step97963⟩, True.intro⟩, True.intro⟩, step97964⟩, True.intro⟩, step97965⟩, True.intro⟩, step97966⟩, True.intro⟩
  decide +kernel

theorem step97967 : Forces 13 101 10 [4,1,0,0,0,7,8,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step97968 : Forces 13 101 10 [4,1,9,0,0,7,8,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step163913 : Forces 13 101 11 [4,1,0,9,0,7,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163914 : Forces 13 101 11 [4,1,10,9,0,7,8,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step163915 : Forces 13 101 11 [4,1,0,9,10,7,8,6,0,3,0,2] [] Required := by
  refine priced 33 [(2,p 0xc98b519312818938a4984a4a3c718830c2),(1,p 0x19316a2a4a5024418818c2)] ?_
  decide +kernel

theorem step163916 : Forces 13 101 11 [4,1,0,9,0,7,8,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163917 : Forces 13 101 11 [4,1,0,9,0,7,8,6,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97969 : Forces 13 101 10 [4,1,0,9,0,7,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step163913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163914⟩, True.intro⟩, step163915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163916⟩, True.intro⟩, step163917⟩, True.intro⟩
  decide +kernel

theorem step97970 : Forces 13 101 10 [4,1,0,0,9,7,8,6,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97971 : Forces 13 101 10 [4,1,0,0,0,7,8,6,9,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step97972 : Forces 13 101 10 [4,1,0,0,0,7,8,6,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step47874 : Forces 13 101 9 [4,1,0,0,0,7,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97968⟩, step97969⟩, step97970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97971⟩, True.intro⟩, step97972⟩, True.intro⟩
  decide +kernel

theorem step47875 : Forces 13 101 9 [4,1,0,0,0,7,0,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97973 : Forces 13 101 10 [4,1,0,0,0,7,0,6,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97974 : Forces 13 101 10 [4,1,9,0,0,7,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97975 : Forces 13 101 10 [4,1,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step347738 : Forces 13 101 13 [4,1,0,0,9,7,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step347739 : Forces 13 101 13 [4,1,12,0,9,7,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step431734 : Forces 13 101 15 [4,1,0,12,9,7,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step431735 : Forces 13 101 15 [4,1,14,12,9,7,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x32525044839839ca),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step431736 : Forces 13 101 15 [4,1,0,12,9,7,14,6,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step431737 : Forces 13 101 15 [4,1,0,12,9,7,0,6,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step403159 : Forces 13 101 14 [4,1,0,12,9,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step431734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431736⟩, True.intro⟩, step431737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347740 : Forces 13 101 13 [4,1,0,12,9,7,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step403159
  decide +kernel

theorem step347741 : Forces 13 101 13 [4,1,0,0,9,7,12,6,0,3,8,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step347742 : Forces 13 101 13 [4,1,0,0,9,7,0,6,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step250881 : Forces 13 101 12 [4,1,0,0,9,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step347738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347739⟩, step347740⟩, True.intro⟩, True.intro⟩, step347741⟩, True.intro⟩, step347742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163918 : Forces 13 101 11 [4,1,0,0,9,7,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step250881
  decide +kernel

theorem step97976 : Forces 13 101 10 [4,1,0,0,9,7,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step163918
  decide +kernel

theorem step97977 : Forces 13 101 10 [4,1,0,0,0,7,9,6,0,3,8,2] [] Required := by
  refine priced 9998 [(588,p 0xc98940c49c4a4c44f2c518828c2),(2353,p 0x25291648e18c4),(1765,p 0x162108)] ?_
  decide +kernel

theorem step97978 : Forces 13 101 10 [4,1,0,0,0,7,0,6,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47876 : Forces 13 101 9 [4,1,0,0,0,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step97973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97974⟩, step97975⟩, step97976⟩, True.intro⟩, step97977⟩, True.intro⟩, step97978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20893 : Forces 13 101 8 [4,1,0,0,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step47870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47871⟩, step47872⟩, step47873⟩, True.intro⟩, step47874⟩, True.intro⟩, step47875⟩, True.intro⟩, step47876⟩, True.intro⟩
  decide +kernel

theorem step47877 : Forces 13 101 9 [4,1,0,0,0,0,7,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47878 : Forces 13 101 9 [4,1,8,0,0,0,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step97979 : Forces 13 101 10 [4,1,0,8,0,0,7,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97980 : Forces 13 101 10 [4,1,9,8,0,0,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step97981 : Forces 13 101 10 [4,1,0,8,9,0,7,6,0,3,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step163919 : Forces 13 101 11 [4,1,0,8,0,9,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163920 : Forces 13 101 11 [4,1,10,8,0,9,7,6,0,3,0,2] [] Required := by
  refine priced 10004 [(541,p 0x19316a326250292714931118a40c51862882942),(270,p 0x19316a2a525025271a2948),(1081,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step163921 : Forces 13 101 11 [4,1,0,8,10,9,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163922 : Forces 13 101 11 [4,1,0,8,0,9,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step163923 : Forces 13 101 11 [4,1,0,8,0,9,7,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step97982 : Forces 13 101 10 [4,1,0,8,0,9,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step163919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163920⟩, True.intro⟩, step163921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163922⟩, True.intro⟩, step163923⟩, True.intro⟩
  decide +kernel

theorem step97983 : Forces 13 101 10 [4,1,0,8,0,0,7,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step163924 : Forces 13 101 11 [4,1,0,8,0,0,7,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163925 : Forces 13 101 11 [4,1,10,8,0,0,7,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163926 : Forces 13 101 11 [4,1,0,8,10,0,7,6,0,3,9,2] [] Required := by
  refine priced 10002 [(385,p 0x64c4a0524e44831439882c518828c2),(384,p 0x64a4a0524e44831439882c518828c2),(385,p 0x64a4a0524e44831439882c518820c2),(769,p 0x318c)] ?_
  decide +kernel

theorem step163927 : Forces 13 101 11 [4,1,0,8,0,10,7,6,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x32525029271e314824418820c2),(2,p 0x4a5214a50e18c4),(3,p 0x294a)] ?_
  decide +kernel

theorem step163928 : Forces 13 101 11 [4,1,0,8,0,0,7,6,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step97984 : Forces 13 101 10 [4,1,0,8,0,0,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step163924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163925⟩, True.intro⟩, step163926⟩, step163927⟩, True.intro⟩, True.intro⟩, step163928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47879 : Forces 13 101 9 [4,1,0,8,0,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97980⟩, True.intro⟩, step97981⟩, step97982⟩, True.intro⟩, True.intro⟩, step97983⟩, True.intro⟩, step97984⟩, True.intro⟩
  decide +kernel

theorem step97985 : Forces 13 101 10 [4,1,0,0,8,0,7,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97986 : Forces 13 101 10 [4,1,9,0,8,0,7,6,0,3,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d464a4a0524e44831468a41852082902),(228,p 0x3262d464a4a0524e44831458a41852082102),(1136,p 0x3262d454a4a04a4e44731458841842082102),(682,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step97987 : Forces 13 101 10 [4,1,0,9,8,0,7,6,0,3,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97988 : Forces 13 101 10 [4,1,0,0,8,9,7,6,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97989 : Forces 13 101 10 [4,1,0,0,8,0,7,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step97990 : Forces 13 101 10 [4,1,0,0,8,0,7,6,0,3,9,2] [] Required := by
  refine priced 9999 [(119,p 0xc98940c49ca9062912c518828c2),(595,p 0xc98940a49c890628f2c518828c2),(1191,p 0xa4a478c628b1c318818c2),(357,p 0x63182108)] ?_
  decide +kernel

theorem step47880 : Forces 13 101 9 [4,1,0,0,8,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97986⟩, step97987⟩, True.intro⟩, step97988⟩, True.intro⟩, True.intro⟩, step97989⟩, True.intro⟩, step97990⟩, True.intro⟩
  decide +kernel

theorem step97991 : Forces 13 101 10 [4,1,0,0,0,8,7,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step97992 : Forces 13 101 10 [4,1,9,0,0,8,7,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step163929 : Forces 13 101 11 [4,1,0,9,0,8,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163930 : Forces 13 101 11 [4,1,10,9,0,8,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step163931 : Forces 13 101 11 [4,1,0,9,10,8,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163932 : Forces 13 101 11 [4,1,0,9,0,8,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step163933 : Forces 13 101 11 [4,1,0,9,0,8,7,6,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97993 : Forces 13 101 10 [4,1,0,9,0,8,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step163929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163930⟩, True.intro⟩, step163931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163932⟩, True.intro⟩, step163933⟩, True.intro⟩
  decide +kernel

theorem step97994 : Forces 13 101 10 [4,1,0,0,9,8,7,6,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97995 : Forces 13 101 10 [4,1,0,0,0,8,7,6,9,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step97996 : Forces 13 101 10 [4,1,0,0,0,8,7,6,0,3,9,2] [] Required := by
  refine priced 10005 [(556,p 0xc98940c49c4a4c4512c518828c2),(555,p 0x264a502c91c318818c2),(1667,p 0x25291648e18c4),(1666,p 0x162108)] ?_
  decide +kernel

theorem step47881 : Forces 13 101 9 [4,1,0,0,0,8,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97992⟩, step97993⟩, step97994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97995⟩, True.intro⟩, step97996⟩, True.intro⟩
  decide +kernel

theorem step47882 : Forces 13 101 9 [4,1,0,0,0,0,7,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step47883 : Forces 13 101 9 [4,1,0,0,0,0,7,6,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step20894 : Forces 13 101 8 [4,1,0,0,0,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step47877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47878⟩, step47879⟩, step47880⟩, step47881⟩, True.intro⟩, True.intro⟩, step47882⟩, True.intro⟩, step47883⟩, True.intro⟩
  decide +kernel

theorem step20895 : Forces 13 101 8 [4,1,0,0,0,0,0,6,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step20896 : Forces 13 101 8 [4,1,0,0,0,0,0,6,0,3,7,2] [] Required := by
  refine priced 10002 [(556,p 0x32625055144d2c518820c2),(555,p 0x3252504513cd24418820c2),(556,p 0x525244f34b1c318818c2),(277,p 0x1e69648e18c4),(834,p 0x1e6962108)] ?_
  decide +kernel

theorem step9284 : Forces 13 101 7 [4,1,0,0,0,0,0,0,6,3,0,2] [] Required := by
  refine priced 10003 [(33,p 0x19316a18b49955344f34618830c2),(228,p 0x19316a18b49755344f2c518828c2),(195,p 0x19316a18b4955513cd2c518828c2),(98,p 0x19316a18b4954d13cd2c518820c2),(749,p 0x19316a18b4954d13cd24418818c2),(98,p 0x19316a18b49544f3cd24418818c2),(260,p 0x19316a16b4933cf34b1c318818c2),(33,p 0x79a294a)] ?_
  decide +kernel

theorem step9285 : Forces 13 101 7 [4,1,0,0,0,0,0,0,0,3,6,2] [] Required := by
  refine priced 2 [(1,p 0x2689e69648e18c4),(1,p 0x2689e6962108)] ?_
  decide +kernel

theorem step1124 : Forces 13 101 5 [0,1,4,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10001 [(123,p 0x3262d465955144f1c830c410d),(124,p 0x3262d465955144d18830a410b),(123,p 0x3262d465755144d18830a410b),(124,p 0x3262d465555144b14830a410b),(123,p 0x3262d465545144b1483084109),(618,p 0x3262d46554513cb1483084107),(493,p 0x19316a2a8a289a4884187)] ?_
  decide +kernel

theorem step1125 : Forces 13 101 5 [0,1,0,4,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(195,p 0x3262d465965544829068c310b),(124,p 0x3262d465955144829058a310b),(603,p 0x3262d46554d13c729058a3109),(284,p 0x3262d46554513462904883109),(35,p 0x3262d45534513462904883109),(532,p 0x192d6a2278c6305)] ?_
  decide +kernel

theorem step1126 : Forces 13 101 5 [0,1,0,0,4,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d465955120c51e58a310b),(278,p 0x3262d455344f1cc5163863107),(278,p 0x3262d45513cf1cc5163863107),(278,p 0x3262d44d13cf18c5163863107),(277,p 0x21080c6305)] ?_
  decide +kernel

theorem step1127 : Forces 13 101 5 [0,1,0,0,0,4,0,0,0,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d465544839889a4883109)] ?_
  decide +kernel

theorem step1128 : Forces 13 101 5 [0,1,0,0,0,0,4,0,0,3,0,2] [] Required := by
  refine priced 9998 [(714,p 0x3262d465529072289e58a3109),(357,p 0x3262d465529072279a4883109),(358,p 0x3262d455121071e6963863107),(178,p 0x3262d455121071e5963863105),(357,p 0x3262d44d121071e5923863105)] ?_
  decide +kernel

end Pure13L101
