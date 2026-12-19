import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45557 : Forces 13 101 9 [2,1,0,0,0,0,0,6,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45558 : Forces 13 101 9 [2,1,8,0,0,0,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157273 : Forces 13 101 11 [2,1,0,8,0,0,0,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step157274 : Forces 13 101 11 [2,1,10,8,0,0,0,6,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a479a294a)] ?_
  decide +kernel

theorem step239866 : Forces 13 101 12 [2,1,0,8,10,0,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step239867 : Forces 13 101 12 [2,1,11,8,10,0,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396881 : Forces 13 101 14 [2,1,0,8,10,11,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396882 : Forces 13 101 14 [2,1,13,8,10,11,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429465 : Forces 13 101 15 [2,1,0,8,10,11,13,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429466 : Forces 13 101 15 [2,1,14,8,10,11,13,6,0,7,5,4] [] Required := by
  refine priced 10000 [(5000,p 0x5252)] ?_
  decide +kernel

theorem step429467 : Forces 13 101 15 [2,1,0,8,10,11,13,6,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step396883 : Forces 13 101 14 [2,1,0,8,10,11,13,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step429465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396884 : Forces 13 101 14 [2,1,0,8,10,11,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step335336 : Forces 13 101 13 [2,1,0,8,10,11,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396883⟩, True.intro⟩, step396884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239868 : Forces 13 101 12 [2,1,0,8,10,11,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335336
  decide +kernel

theorem step396885 : Forces 13 101 14 [2,1,0,8,10,0,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396886 : Forces 13 101 14 [2,1,13,8,10,0,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429468 : Forces 13 101 15 [2,1,0,8,10,13,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429469 : Forces 13 101 15 [2,1,14,8,10,13,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429470 : Forces 13 101 15 [2,1,0,8,10,13,11,6,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step396887 : Forces 13 101 14 [2,1,0,8,10,13,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step429468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396888 : Forces 13 101 14 [2,1,0,8,10,0,11,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step335337 : Forces 13 101 13 [2,1,0,8,10,0,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396886⟩, True.intro⟩, True.intro⟩, step396887⟩, True.intro⟩, True.intro⟩, step396888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239869 : Forces 13 101 12 [2,1,0,8,10,0,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335337
  decide +kernel

theorem step239870 : Forces 13 101 12 [2,1,0,8,10,0,0,6,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step157275 : Forces 13 101 11 [2,1,0,8,10,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239867⟩, True.intro⟩, True.intro⟩, step239868⟩, step239869⟩, True.intro⟩, step239870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239871 : Forces 13 101 12 [2,1,0,8,0,10,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239872 : Forces 13 101 12 [2,1,11,8,0,10,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396889 : Forces 13 101 14 [2,1,0,8,11,10,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396890 : Forces 13 101 14 [2,1,13,8,11,10,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396891 : Forces 13 101 14 [2,1,0,8,11,10,13,6,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step396892 : Forces 13 101 14 [2,1,0,8,11,10,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step335338 : Forces 13 101 13 [2,1,0,8,11,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396891⟩, True.intro⟩, step396892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239873 : Forces 13 101 12 [2,1,0,8,11,10,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335338
  decide +kernel

theorem step396893 : Forces 13 101 14 [2,1,0,8,0,10,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396894 : Forces 13 101 14 [2,1,13,8,0,10,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396895 : Forces 13 101 14 [2,1,0,8,13,10,11,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step396896 : Forces 13 101 14 [2,1,0,8,0,10,11,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step335339 : Forces 13 101 13 [2,1,0,8,0,10,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396894⟩, True.intro⟩, step396895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239874 : Forces 13 101 12 [2,1,0,8,0,10,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335339
  decide +kernel

theorem step239875 : Forces 13 101 12 [2,1,0,8,0,10,0,6,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157276 : Forces 13 101 11 [2,1,0,8,0,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239872⟩, True.intro⟩, step239873⟩, True.intro⟩, step239874⟩, True.intro⟩, step239875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157277 : Forces 13 101 11 [2,1,0,8,0,0,10,6,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157278 : Forces 13 101 11 [2,1,0,8,0,0,0,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93728 : Forces 13 101 10 [2,1,0,8,0,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step157273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157274⟩, True.intro⟩, step157275⟩, step157276⟩, step157277⟩, True.intro⟩, step157278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45559 : Forces 13 101 9 [2,1,0,8,0,0,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93728
  decide +kernel

theorem step157279 : Forces 13 101 11 [2,1,0,0,8,0,0,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step157280 : Forces 13 101 11 [2,1,10,0,8,0,0,6,0,7,5,4] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step239876 : Forces 13 101 12 [2,1,0,10,8,0,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step239877 : Forces 13 101 12 [2,1,11,10,8,0,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396897 : Forces 13 101 14 [2,1,0,10,8,11,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396898 : Forces 13 101 14 [2,1,13,10,8,11,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396899 : Forces 13 101 14 [2,1,0,10,8,11,13,6,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396900 : Forces 13 101 14 [2,1,0,10,8,11,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step335340 : Forces 13 101 13 [2,1,0,10,8,11,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396899⟩, True.intro⟩, step396900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239878 : Forces 13 101 12 [2,1,0,10,8,11,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335340
  decide +kernel

theorem step396901 : Forces 13 101 14 [2,1,0,10,8,0,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396902 : Forces 13 101 14 [2,1,13,10,8,0,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429471 : Forces 13 101 15 [2,1,0,10,8,13,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429472 : Forces 13 101 15 [2,1,14,10,8,13,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429473 : Forces 13 101 15 [2,1,0,10,8,13,11,6,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step396903 : Forces 13 101 14 [2,1,0,10,8,13,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step429471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396904 : Forces 13 101 14 [2,1,0,10,8,0,11,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step335341 : Forces 13 101 13 [2,1,0,10,8,0,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396902⟩, True.intro⟩, True.intro⟩, step396903⟩, True.intro⟩, True.intro⟩, step396904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239879 : Forces 13 101 12 [2,1,0,10,8,0,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335341
  decide +kernel

theorem step239880 : Forces 13 101 12 [2,1,0,10,8,0,0,6,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step157281 : Forces 13 101 11 [2,1,0,10,8,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239877⟩, True.intro⟩, True.intro⟩, step239878⟩, step239879⟩, True.intro⟩, step239880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239881 : Forces 13 101 12 [2,1,0,0,8,10,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step239882 : Forces 13 101 12 [2,1,11,0,8,10,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396905 : Forces 13 101 14 [2,1,0,11,8,10,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396906 : Forces 13 101 14 [2,1,13,11,8,10,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396907 : Forces 13 101 14 [2,1,0,11,8,10,13,6,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step396908 : Forces 13 101 14 [2,1,0,11,8,10,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step335342 : Forces 13 101 13 [2,1,0,11,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396907⟩, True.intro⟩, step396908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239883 : Forces 13 101 12 [2,1,0,11,8,10,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335342
  decide +kernel

theorem step396909 : Forces 13 101 14 [2,1,0,0,8,10,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396910 : Forces 13 101 14 [2,1,13,0,8,10,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396911 : Forces 13 101 14 [2,1,0,13,8,10,11,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step396912 : Forces 13 101 14 [2,1,0,0,8,10,11,6,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step335343 : Forces 13 101 13 [2,1,0,0,8,10,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396910⟩, step396911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239884 : Forces 13 101 12 [2,1,0,0,8,10,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335343
  decide +kernel

theorem step239885 : Forces 13 101 12 [2,1,0,0,8,10,0,6,11,7,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step157282 : Forces 13 101 11 [2,1,0,0,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239882⟩, step239883⟩, True.intro⟩, True.intro⟩, step239884⟩, True.intro⟩, step239885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157283 : Forces 13 101 11 [2,1,0,0,8,0,10,6,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157284 : Forces 13 101 11 [2,1,0,0,8,0,0,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93729 : Forces 13 101 10 [2,1,0,0,8,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step157279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157280⟩, step157281⟩, True.intro⟩, step157282⟩, step157283⟩, True.intro⟩, step157284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45560 : Forces 13 101 9 [2,1,0,0,8,0,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93729
  decide +kernel

theorem step157285 : Forces 13 101 11 [2,1,0,0,0,8,0,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157286 : Forces 13 101 11 [2,1,10,0,0,8,0,6,0,7,5,4] [] Required := by
  refine priced 10002 [(952,p 0xc9494111ce61a58841842082102),(477,p 0xa9294111ce61a58841842082102),(2857,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step239886 : Forces 13 101 12 [2,1,0,10,0,8,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239887 : Forces 13 101 12 [2,1,11,10,0,8,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396913 : Forces 13 101 14 [2,1,0,10,11,8,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396914 : Forces 13 101 14 [2,1,13,10,11,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396915 : Forces 13 101 14 [2,1,0,10,11,8,13,6,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step396916 : Forces 13 101 14 [2,1,0,10,11,8,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step335344 : Forces 13 101 13 [2,1,0,10,11,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396915⟩, True.intro⟩, step396916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239888 : Forces 13 101 12 [2,1,0,10,11,8,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335344
  decide +kernel

theorem step396917 : Forces 13 101 14 [2,1,0,10,0,8,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396918 : Forces 13 101 14 [2,1,13,10,0,8,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429474 : Forces 13 101 15 [2,1,0,10,13,8,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429475 : Forces 13 101 15 [2,1,14,10,13,8,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429476 : Forces 13 101 15 [2,1,0,10,13,8,11,6,14,7,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step396919 : Forces 13 101 14 [2,1,0,10,13,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step429474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396920 : Forces 13 101 14 [2,1,0,10,0,8,11,6,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step335345 : Forces 13 101 13 [2,1,0,10,0,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396918⟩, True.intro⟩, step396919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239889 : Forces 13 101 12 [2,1,0,10,0,8,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335345
  decide +kernel

theorem step239890 : Forces 13 101 12 [2,1,0,10,0,8,0,6,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157287 : Forces 13 101 11 [2,1,0,10,0,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239887⟩, True.intro⟩, step239888⟩, True.intro⟩, step239889⟩, True.intro⟩, step239890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239891 : Forces 13 101 12 [2,1,0,0,10,8,0,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step239892 : Forces 13 101 12 [2,1,11,0,10,8,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396921 : Forces 13 101 14 [2,1,0,11,10,8,0,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step396922 : Forces 13 101 14 [2,1,13,11,10,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396923 : Forces 13 101 14 [2,1,0,11,10,8,13,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step396924 : Forces 13 101 14 [2,1,0,11,10,8,0,6,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step335346 : Forces 13 101 13 [2,1,0,11,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396923⟩, True.intro⟩, step396924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239893 : Forces 13 101 12 [2,1,0,11,10,8,0,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335346
  decide +kernel

theorem step396925 : Forces 13 101 14 [2,1,0,0,10,8,11,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396926 : Forces 13 101 14 [2,1,13,0,10,8,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step429477 : Forces 13 101 15 [2,1,0,13,10,8,11,6,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429478 : Forces 13 101 15 [2,1,14,13,10,8,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429479 : Forces 13 101 15 [2,1,0,13,10,8,11,6,14,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step396927 : Forces 13 101 14 [2,1,0,13,10,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step429477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396928 : Forces 13 101 14 [2,1,0,0,10,8,11,6,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step335347 : Forces 13 101 13 [2,1,0,0,10,8,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396926⟩, step396927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239894 : Forces 13 101 12 [2,1,0,0,10,8,11,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335347
  decide +kernel

theorem step239895 : Forces 13 101 12 [2,1,0,0,10,8,0,6,11,7,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step157288 : Forces 13 101 11 [2,1,0,0,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239892⟩, step239893⟩, True.intro⟩, True.intro⟩, step239894⟩, True.intro⟩, step239895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157289 : Forces 13 101 11 [2,1,0,0,0,8,10,6,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157290 : Forces 13 101 11 [2,1,0,0,0,8,0,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93730 : Forces 13 101 10 [2,1,0,0,0,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step157285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157286⟩, step157287⟩, step157288⟩, True.intro⟩, step157289⟩, True.intro⟩, step157290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45561 : Forces 13 101 9 [2,1,0,0,0,8,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93730
  decide +kernel

theorem step157291 : Forces 13 101 11 [2,1,0,0,0,0,8,6,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step157292 : Forces 13 101 11 [2,1,10,0,0,0,8,6,0,7,5,4] [] Required := by
  refine priced 2 [(1,p 0x99294063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step239896 : Forces 13 101 12 [2,1,0,10,0,0,8,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239897 : Forces 13 101 12 [2,1,11,10,0,0,8,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396929 : Forces 13 101 14 [2,1,0,10,11,0,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396930 : Forces 13 101 14 [2,1,13,10,11,0,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396931 : Forces 13 101 14 [2,1,0,10,11,13,8,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step396932 : Forces 13 101 14 [2,1,0,10,11,0,8,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step335348 : Forces 13 101 13 [2,1,0,10,11,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396930⟩, True.intro⟩, True.intro⟩, step396931⟩, True.intro⟩, True.intro⟩, step396932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239898 : Forces 13 101 12 [2,1,0,10,11,0,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335348
  decide +kernel

theorem step396933 : Forces 13 101 14 [2,1,0,10,0,11,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396934 : Forces 13 101 14 [2,1,13,10,0,11,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443383 : Forces 13 101 16 [2,1,0,10,13,11,8,6,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443384 : Forces 13 101 16 [2,1,15,10,13,11,8,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step450446 : Forces 13 101 18 [2,1,0,10,13,11,8,6,15,7,5,4] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450447 : Forces 13 101 18 [2,1,17,10,13,11,8,6,15,7,5,4] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step448936 : Forces 13 101 17 [2,1,0,10,13,11,8,6,15,7,5,4] [] Required := by
  refine splitGap ?_ step450446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443385 : Forces 13 101 16 [2,1,0,10,13,11,8,6,15,7,5,4] [] Required := by
  refine advance 9 12 ?_ step448936
  decide +kernel

theorem step429480 : Forces 13 101 15 [2,1,0,10,13,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step443383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396935 : Forces 13 101 14 [2,1,0,10,13,11,8,6,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step429480
  decide +kernel

theorem step396936 : Forces 13 101 14 [2,1,0,10,0,11,8,6,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step335349 : Forces 13 101 13 [2,1,0,10,0,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396934⟩, True.intro⟩, step396935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239899 : Forces 13 101 12 [2,1,0,10,0,11,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335349
  decide +kernel

theorem step239900 : Forces 13 101 12 [2,1,0,10,0,0,8,6,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157293 : Forces 13 101 11 [2,1,0,10,0,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239897⟩, True.intro⟩, step239898⟩, step239899⟩, True.intro⟩, True.intro⟩, step239900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239901 : Forces 13 101 12 [2,1,0,0,10,0,8,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239902 : Forces 13 101 12 [2,1,11,0,10,0,8,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396937 : Forces 13 101 14 [2,1,0,11,10,0,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step396938 : Forces 13 101 14 [2,1,13,11,10,0,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396939 : Forces 13 101 14 [2,1,0,11,10,13,8,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step396940 : Forces 13 101 14 [2,1,0,11,10,0,8,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step335350 : Forces 13 101 13 [2,1,0,11,10,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396938⟩, True.intro⟩, True.intro⟩, step396939⟩, True.intro⟩, True.intro⟩, step396940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239903 : Forces 13 101 12 [2,1,0,11,10,0,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335350
  decide +kernel

theorem step396941 : Forces 13 101 14 [2,1,0,0,10,11,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step396942 : Forces 13 101 14 [2,1,13,0,10,11,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step443386 : Forces 13 101 16 [2,1,0,13,10,11,8,6,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443387 : Forces 13 101 16 [2,1,15,13,10,11,8,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443388 : Forces 13 101 16 [2,1,0,13,10,11,8,6,15,7,5,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step429481 : Forces 13 101 15 [2,1,0,13,10,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step443386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396943 : Forces 13 101 14 [2,1,0,13,10,11,8,6,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step429481
  decide +kernel

theorem step396944 : Forces 13 101 14 [2,1,0,0,10,11,8,6,13,7,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step335351 : Forces 13 101 13 [2,1,0,0,10,11,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396942⟩, step396943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239904 : Forces 13 101 12 [2,1,0,0,10,11,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335351
  decide +kernel

theorem step239905 : Forces 13 101 12 [2,1,0,0,10,0,8,6,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157294 : Forces 13 101 11 [2,1,0,0,10,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239902⟩, step239903⟩, True.intro⟩, step239904⟩, True.intro⟩, True.intro⟩, step239905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239906 : Forces 13 101 12 [2,1,0,0,0,10,8,6,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step239907 : Forces 13 101 12 [2,1,11,0,0,10,8,6,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step396945 : Forces 13 101 14 [2,1,0,11,0,10,8,6,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step396946 : Forces 13 101 14 [2,1,13,11,0,10,8,6,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step396947 : Forces 13 101 14 [2,1,0,11,13,10,8,6,0,7,5,4] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step396948 : Forces 13 101 14 [2,1,0,11,0,10,8,6,13,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step335352 : Forces 13 101 13 [2,1,0,11,0,10,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step396945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396946⟩, True.intro⟩, step396947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239908 : Forces 13 101 12 [2,1,0,11,0,10,8,6,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step335352
  decide +kernel

theorem step239909 : Forces 13 101 12 [2,1,0,0,11,10,8,6,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step239910 : Forces 13 101 12 [2,1,0,0,0,10,8,6,11,7,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step157295 : Forces 13 101 11 [2,1,0,0,0,10,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step239906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239907⟩, step239908⟩, step239909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157296 : Forces 13 101 11 [2,1,0,0,0,0,8,6,10,7,5,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step93731 : Forces 13 101 10 [2,1,0,0,0,0,8,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step157291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157292⟩, step157293⟩, step157294⟩, step157295⟩, True.intro⟩, True.intro⟩, step157296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45562 : Forces 13 101 9 [2,1,0,0,0,0,8,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step93731
  decide +kernel

theorem step45563 : Forces 13 101 9 [2,1,0,0,0,0,0,6,8,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step20071 : Forces 13 101 8 [2,1,0,0,0,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step45557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45558⟩, step45559⟩, step45560⟩, step45561⟩, step45562⟩, True.intro⟩, step45563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20072 : Forces 13 101 8 [2,1,0,0,0,0,0,0,6,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step20073 : Forces 13 101 8 [2,1,7,0,0,0,0,0,6,0,5,4] [] Required := by
  refine priced 10002 [(476,p 0x64c524ca689e68a41852082902),(953,p 0x64c5249a689e68841842082102),(1428,p 0x2279a294a)] ?_
  decide +kernel

end Pure13L101
