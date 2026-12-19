import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43167 : Forces 13 101 9 [1,0,0,0,6,0,0,4,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step233313 : Forces 13 101 12 [1,8,0,0,6,0,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step394002 : Forces 13 101 14 [1,8,11,0,6,0,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step394003 : Forces 13 101 14 [1,8,11,13,6,0,0,4,0,7,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step394004 : Forces 13 101 14 [1,8,11,0,6,13,0,4,0,7,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step428156 : Forces 13 101 15 [1,8,11,0,6,0,13,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step428157 : Forces 13 101 15 [1,8,11,14,6,0,13,4,0,7,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step428158 : Forces 13 101 15 [1,8,11,0,6,14,13,4,0,7,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step428159 : Forces 13 101 15 [1,8,11,0,6,0,13,4,14,7,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step394005 : Forces 13 101 14 [1,8,11,0,6,0,13,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step428156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428157⟩, True.intro⟩, step428158⟩, True.intro⟩, True.intro⟩, step428159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394006 : Forces 13 101 14 [1,8,11,0,6,0,0,4,13,7,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step328299 : Forces 13 101 13 [1,8,11,0,6,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step394002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394003⟩, True.intro⟩, step394004⟩, step394005⟩, True.intro⟩, step394006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233314 : Forces 13 101 12 [1,8,11,0,6,0,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step328299
  decide +kernel

theorem step394007 : Forces 13 101 14 [1,8,0,11,6,0,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step394008 : Forces 13 101 14 [1,8,13,11,6,0,0,4,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step428160 : Forces 13 101 15 [1,8,0,11,6,13,0,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442928 : Forces 13 101 16 [1,8,14,11,6,13,0,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442929 : Forces 13 101 16 [1,8,14,11,6,13,15,4,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442930 : Forces 13 101 16 [1,8,14,11,6,13,0,4,15,7,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step428161 : Forces 13 101 15 [1,8,14,11,6,13,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442929⟩, True.intro⟩, step442930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442931 : Forces 13 101 16 [1,8,0,11,6,13,14,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448845 : Forces 13 101 17 [1,8,15,11,6,13,14,4,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448846 : Forces 13 101 17 [1,8,15,11,6,13,14,4,16,7,3,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step442932 : Forces 13 101 16 [1,8,15,11,6,13,14,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step448845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442933 : Forces 13 101 16 [1,8,0,11,6,13,14,4,15,7,3,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step428162 : Forces 13 101 15 [1,8,0,11,6,13,14,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428163 : Forces 13 101 15 [1,8,0,11,6,13,0,4,14,7,3,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step394009 : Forces 13 101 14 [1,8,0,11,6,13,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step428160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428162⟩, True.intro⟩, step428163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394010 : Forces 13 101 14 [1,8,0,11,6,0,13,4,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step394011 : Forces 13 101 14 [1,8,0,11,6,0,0,4,13,7,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step328300 : Forces 13 101 13 [1,8,0,11,6,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step394007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394008⟩, True.intro⟩, True.intro⟩, step394009⟩, step394010⟩, True.intro⟩, step394011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233315 : Forces 13 101 12 [1,8,0,11,6,0,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step328300
  decide +kernel

theorem step394012 : Forces 13 101 14 [1,8,0,0,6,11,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step428164 : Forces 13 101 15 [1,8,13,0,6,11,0,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442934 : Forces 13 101 16 [1,8,13,14,6,11,0,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442935 : Forces 13 101 16 [1,8,13,14,6,11,15,4,0,7,3,2] [] Required := by
  refine collision 0 4 4 8 36 ?_
  decide +kernel

theorem step442936 : Forces 13 101 16 [1,8,13,14,6,11,0,4,15,7,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step428165 : Forces 13 101 15 [1,8,13,14,6,11,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442935⟩, True.intro⟩, step442936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442937 : Forces 13 101 16 [1,8,13,0,6,11,14,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step442938 : Forces 13 101 16 [1,8,13,15,6,11,14,4,0,7,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step442939 : Forces 13 101 16 [1,8,13,0,6,11,14,4,15,7,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step428166 : Forces 13 101 15 [1,8,13,0,6,11,14,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428167 : Forces 13 101 15 [1,8,13,0,6,11,0,4,14,7,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step394013 : Forces 13 101 14 [1,8,13,0,6,11,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step428164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428165⟩, True.intro⟩, True.intro⟩, step428166⟩, True.intro⟩, step428167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428168 : Forces 13 101 15 [1,8,0,13,6,11,0,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442940 : Forces 13 101 16 [1,8,14,13,6,11,0,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442941 : Forces 13 101 16 [1,8,14,13,6,11,15,4,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step442942 : Forces 13 101 16 [1,8,14,13,6,11,0,4,15,7,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step428169 : Forces 13 101 15 [1,8,14,13,6,11,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442941⟩, True.intro⟩, step442942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442943 : Forces 13 101 16 [1,8,0,13,6,11,14,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448847 : Forces 13 101 17 [1,8,15,13,6,11,14,4,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448848 : Forces 13 101 17 [1,8,15,13,6,11,14,4,16,7,3,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step442944 : Forces 13 101 16 [1,8,15,13,6,11,14,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step448847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442945 : Forces 13 101 16 [1,8,0,13,6,11,14,4,15,7,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step428170 : Forces 13 101 15 [1,8,0,13,6,11,14,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428171 : Forces 13 101 15 [1,8,0,13,6,11,0,4,14,7,3,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step394014 : Forces 13 101 14 [1,8,0,13,6,11,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step428168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428170⟩, True.intro⟩, step428171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394015 : Forces 13 101 14 [1,8,0,0,6,11,13,4,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step394016 : Forces 13 101 14 [1,8,0,0,6,11,0,4,13,7,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step328301 : Forces 13 101 13 [1,8,0,0,6,11,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step394012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394013⟩, step394014⟩, True.intro⟩, True.intro⟩, step394015⟩, True.intro⟩, step394016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233316 : Forces 13 101 12 [1,8,0,0,6,11,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step328301
  decide +kernel

theorem step233317 : Forces 13 101 12 [1,8,0,0,6,0,11,4,0,7,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98940a49c890628d2c418820c2),(3,p 0x18c61218c6)] ?_
  decide +kernel

theorem step233318 : Forces 13 101 12 [1,8,0,0,6,0,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step152643 : Forces 13 101 11 [1,8,0,0,6,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233314⟩, step233315⟩, True.intro⟩, step233316⟩, step233317⟩, True.intro⟩, step233318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89739 : Forces 13 101 10 [1,8,0,0,6,0,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152643
  decide +kernel

theorem step43168 : Forces 13 101 9 [1,8,0,0,6,0,0,4,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step89739
  decide +kernel

theorem step89740 : Forces 13 101 10 [1,0,8,0,6,0,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step89741 : Forces 13 101 10 [1,9,8,0,6,0,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89742 : Forces 13 101 10 [1,0,8,9,6,0,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc989413448314318818c3162882),(556,p 0x1118c60a1082),(555,p 0x22318c)] ?_
  decide +kernel

theorem step233319 : Forces 13 101 12 [1,0,8,0,6,9,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step233320 : Forces 13 101 12 [1,11,8,0,6,9,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233321 : Forces 13 101 12 [1,0,8,11,6,9,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step233322 : Forces 13 101 12 [1,0,8,0,6,9,11,4,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233323 : Forces 13 101 12 [1,0,8,0,6,9,0,4,11,7,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step152644 : Forces 13 101 11 [1,0,8,0,6,9,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233320⟩, True.intro⟩, step233321⟩, True.intro⟩, True.intro⟩, step233322⟩, True.intro⟩, step233323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89743 : Forces 13 101 10 [1,0,8,0,6,9,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152644
  decide +kernel

theorem step233324 : Forces 13 101 12 [1,0,8,0,6,0,9,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step233325 : Forces 13 101 12 [1,11,8,0,6,0,9,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233326 : Forces 13 101 12 [1,0,8,11,6,0,9,4,0,7,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step233327 : Forces 13 101 12 [1,0,8,0,6,11,9,4,0,7,3,2] [] Required := by
  refine priced 10003 [(455,p 0x32625031271293111883162882),(454,p 0x19312812938d14830e1882),(2273,p 0x10840a1082)] ?_
  decide +kernel

theorem step233328 : Forces 13 101 12 [1,0,8,0,6,0,9,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step152645 : Forces 13 101 11 [1,0,8,0,6,0,9,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233325⟩, True.intro⟩, step233326⟩, True.intro⟩, step233327⟩, True.intro⟩, True.intro⟩, step233328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89744 : Forces 13 101 10 [1,0,8,0,6,0,9,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152645
  decide +kernel

theorem step89745 : Forces 13 101 10 [1,0,8,0,6,0,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step43169 : Forces 13 101 9 [1,0,8,0,6,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89741⟩, True.intro⟩, step89742⟩, True.intro⟩, step89743⟩, step89744⟩, True.intro⟩, step89745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43170 : Forces 13 101 9 [1,0,0,8,6,0,0,4,0,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1931282a89062883106962882),(1667,p 0x4a523c631838a1082)] ?_
  decide +kernel

theorem step89746 : Forces 13 101 10 [1,0,0,0,6,8,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step89747 : Forces 13 101 10 [1,9,0,0,6,8,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step233329 : Forces 13 101 12 [1,0,9,0,6,8,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step233330 : Forces 13 101 12 [1,11,9,0,6,8,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233331 : Forces 13 101 12 [1,0,9,11,6,8,0,4,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca1ce4122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step233332 : Forces 13 101 12 [1,0,9,0,6,8,11,4,0,7,3,2] [] Required := by
  refine priced 10003 [(455,p 0x32625031271293111883162882),(454,p 0x19312812938d14830e1882),(2273,p 0x10840a1082)] ?_
  decide +kernel

theorem step233333 : Forces 13 101 12 [1,0,9,0,6,8,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step152646 : Forces 13 101 11 [1,0,9,0,6,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233330⟩, True.intro⟩, step233331⟩, True.intro⟩, True.intro⟩, step233332⟩, True.intro⟩, step233333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89748 : Forces 13 101 10 [1,0,9,0,6,8,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152646
  decide +kernel

theorem step89749 : Forces 13 101 10 [1,0,0,9,6,8,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941320e61072873906922082),(1111,p 0x739c38a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step89750 : Forces 13 101 10 [1,0,0,0,6,8,9,4,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c5a4c2525226962882),(2,p 0x1325281638e1882),(2,p 0x1638a1082)] ?_
  decide +kernel

theorem step89751 : Forces 13 101 10 [1,0,0,0,6,8,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step43171 : Forces 13 101 9 [1,0,0,0,6,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89747⟩, step89748⟩, step89749⟩, True.intro⟩, True.intro⟩, step89750⟩, True.intro⟩, step89751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43172 : Forces 13 101 9 [1,0,0,0,6,0,8,4,0,7,3,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step43173 : Forces 13 101 9 [1,0,0,0,6,0,0,4,8,7,3,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step19325 : Forces 13 101 8 [1,0,0,0,6,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step43167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43168⟩, step43169⟩, step43170⟩, True.intro⟩, step43171⟩, step43172⟩, True.intro⟩, step43173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19326 : Forces 13 101 8 [1,0,0,0,0,6,0,4,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step89752 : Forces 13 101 10 [1,7,0,0,0,6,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step152647 : Forces 13 101 11 [1,7,9,0,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step233334 : Forces 13 101 12 [1,7,9,10,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233335 : Forces 13 101 12 [1,7,9,10,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step233336 : Forces 13 101 12 [1,7,9,10,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step328302 : Forces 13 101 13 [1,7,9,10,0,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394017 : Forces 13 101 14 [1,7,9,10,12,6,0,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394018 : Forces 13 101 14 [1,7,9,10,12,6,13,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step394019 : Forces 13 101 14 [1,7,9,10,12,6,0,4,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328303 : Forces 13 101 13 [1,7,9,10,12,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step394017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394018⟩, True.intro⟩, True.intro⟩, step394019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328304 : Forces 13 101 13 [1,7,9,10,0,6,12,4,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step328305 : Forces 13 101 13 [1,7,9,10,0,6,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233337 : Forces 13 101 12 [1,7,9,10,0,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328303⟩, True.intro⟩, step328304⟩, True.intro⟩, True.intro⟩, step328305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233338 : Forces 13 101 12 [1,7,9,10,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152648 : Forces 13 101 11 [1,7,9,10,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233335⟩, True.intro⟩, step233336⟩, True.intro⟩, step233337⟩, step233338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152649 : Forces 13 101 11 [1,7,9,0,10,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step152650 : Forces 13 101 11 [1,7,9,0,0,6,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step233339 : Forces 13 101 12 [1,7,9,0,0,6,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step328306 : Forces 13 101 13 [1,7,9,11,0,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394020 : Forces 13 101 14 [1,7,9,11,12,6,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394021 : Forces 13 101 14 [1,7,9,11,12,6,13,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394022 : Forces 13 101 14 [1,7,9,11,12,6,0,4,10,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328307 : Forces 13 101 13 [1,7,9,11,12,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step394020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394021⟩, True.intro⟩, True.intro⟩, step394022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328308 : Forces 13 101 13 [1,7,9,11,0,6,12,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step328309 : Forces 13 101 13 [1,7,9,11,0,6,0,4,10,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233340 : Forces 13 101 12 [1,7,9,11,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328307⟩, True.intro⟩, step328308⟩, True.intro⟩, True.intro⟩, step328309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233341 : Forces 13 101 12 [1,7,9,0,11,6,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step233342 : Forces 13 101 12 [1,7,9,0,0,6,11,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step233343 : Forces 13 101 12 [1,7,9,0,0,6,0,4,10,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152651 : Forces 13 101 11 [1,7,9,0,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233340⟩, step233341⟩, True.intro⟩, step233342⟩, True.intro⟩, True.intro⟩, step233343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233344 : Forces 13 101 12 [1,7,9,0,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step328310 : Forces 13 101 13 [1,7,9,11,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step428172 : Forces 13 101 15 [1,7,9,11,12,6,0,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step428173 : Forces 13 101 15 [1,7,9,11,12,6,14,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step428174 : Forces 13 101 15 [1,7,9,11,12,6,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step394023 : Forces 13 101 14 [1,7,9,11,12,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428173⟩, True.intro⟩, step428174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328311 : Forces 13 101 13 [1,7,9,11,12,6,0,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step394023
  decide +kernel

theorem step328312 : Forces 13 101 13 [1,7,9,11,0,6,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step328313 : Forces 13 101 13 [1,7,9,11,0,6,0,4,12,10,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step233345 : Forces 13 101 12 [1,7,9,11,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step328310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328311⟩, True.intro⟩, step328312⟩, True.intro⟩, step328313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233346 : Forces 13 101 12 [1,7,9,0,11,6,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step233347 : Forces 13 101 12 [1,7,9,0,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step233348 : Forces 13 101 12 [1,7,9,0,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152652 : Forces 13 101 11 [1,7,9,0,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step233344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233345⟩, step233346⟩, True.intro⟩, step233347⟩, True.intro⟩, step233348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89753 : Forces 13 101 10 [1,7,9,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152648⟩, step152649⟩, True.intro⟩, step152650⟩, True.intro⟩, step152651⟩, step152652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152653 : Forces 13 101 11 [1,7,0,9,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233349 : Forces 13 101 12 [1,7,10,9,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233350 : Forces 13 101 12 [1,7,10,9,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step233351 : Forces 13 101 12 [1,7,10,9,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step328314 : Forces 13 101 13 [1,7,10,9,0,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328315 : Forces 13 101 13 [1,7,10,9,12,6,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328316 : Forces 13 101 13 [1,7,10,9,0,6,12,4,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step328317 : Forces 13 101 13 [1,7,10,9,0,6,0,4,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233352 : Forces 13 101 12 [1,7,10,9,0,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328315⟩, True.intro⟩, step328316⟩, True.intro⟩, True.intro⟩, step328317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328318 : Forces 13 101 13 [1,7,10,9,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step328319 : Forces 13 101 13 [1,7,10,9,12,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328320 : Forces 13 101 13 [1,7,10,9,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328321 : Forces 13 101 13 [1,7,10,9,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233353 : Forces 13 101 12 [1,7,10,9,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328319⟩, True.intro⟩, step328320⟩, True.intro⟩, step328321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152654 : Forces 13 101 11 [1,7,10,9,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233350⟩, True.intro⟩, step233351⟩, True.intro⟩, step233352⟩, step233353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233354 : Forces 13 101 12 [1,7,0,9,10,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233355 : Forces 13 101 12 [1,7,11,9,10,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step328322 : Forces 13 101 13 [1,7,0,9,10,6,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328323 : Forces 13 101 13 [1,7,12,9,10,6,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step328324 : Forces 13 101 13 [1,7,0,9,10,6,11,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step328325 : Forces 13 101 13 [1,7,0,9,10,6,11,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233356 : Forces 13 101 12 [1,7,0,9,10,6,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328324⟩, step328325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328326 : Forces 13 101 13 [1,7,0,9,10,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328327 : Forces 13 101 13 [1,7,12,9,10,6,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step328328 : Forces 13 101 13 [1,7,0,9,10,6,12,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328329 : Forces 13 101 13 [1,7,0,9,10,6,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233357 : Forces 13 101 12 [1,7,0,9,10,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328328⟩, True.intro⟩, True.intro⟩, step328329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233358 : Forces 13 101 12 [1,7,0,9,10,6,0,4,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152655 : Forces 13 101 11 [1,7,0,9,10,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233356⟩, True.intro⟩, step233357⟩, step233358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233359 : Forces 13 101 12 [1,7,0,9,0,6,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step233360 : Forces 13 101 12 [1,7,11,9,0,6,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step233361 : Forces 13 101 12 [1,7,0,9,11,6,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step328330 : Forces 13 101 13 [1,7,0,9,0,6,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step328331 : Forces 13 101 13 [1,7,12,9,0,6,10,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step394024 : Forces 13 101 14 [1,7,0,9,12,6,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394025 : Forces 13 101 14 [1,7,13,9,12,6,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step394026 : Forces 13 101 14 [1,7,0,9,12,6,10,4,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328332 : Forces 13 101 13 [1,7,0,9,12,6,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step394024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328333 : Forces 13 101 13 [1,7,0,9,0,6,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233362 : Forces 13 101 12 [1,7,0,9,0,6,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328331⟩, True.intro⟩, step328332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233363 : Forces 13 101 12 [1,7,0,9,0,6,10,4,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step152656 : Forces 13 101 11 [1,7,0,9,0,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233360⟩, True.intro⟩, step233361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233362⟩, step233363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233364 : Forces 13 101 12 [1,7,0,9,0,6,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step328334 : Forces 13 101 13 [1,7,11,9,0,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328335 : Forces 13 101 13 [1,7,11,9,12,6,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328336 : Forces 13 101 13 [1,7,11,9,0,6,12,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328337 : Forces 13 101 13 [1,7,11,9,0,6,0,4,10,12,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step233365 : Forces 13 101 12 [1,7,11,9,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328335⟩, True.intro⟩, step328336⟩, True.intro⟩, True.intro⟩, step328337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328338 : Forces 13 101 13 [1,7,0,9,11,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328339 : Forces 13 101 13 [1,7,12,9,11,6,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step328340 : Forces 13 101 13 [1,7,0,9,11,6,12,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step328341 : Forces 13 101 13 [1,7,0,9,11,6,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233366 : Forces 13 101 12 [1,7,0,9,11,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328340⟩, True.intro⟩, True.intro⟩, step328341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328342 : Forces 13 101 13 [1,7,0,9,0,6,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step328343 : Forces 13 101 13 [1,7,12,9,0,6,11,4,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step328344 : Forces 13 101 13 [1,7,0,9,12,6,11,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step328345 : Forces 13 101 13 [1,7,0,9,0,6,11,4,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233367 : Forces 13 101 12 [1,7,0,9,0,6,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328343⟩, True.intro⟩, step328344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233368 : Forces 13 101 12 [1,7,0,9,0,6,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152657 : Forces 13 101 11 [1,7,0,9,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233365⟩, True.intro⟩, step233366⟩, True.intro⟩, step233367⟩, True.intro⟩, True.intro⟩, step233368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233369 : Forces 13 101 12 [1,7,0,9,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step328346 : Forces 13 101 13 [1,7,11,9,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step328347 : Forces 13 101 13 [1,7,11,9,12,6,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328348 : Forces 13 101 13 [1,7,11,9,0,6,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328349 : Forces 13 101 13 [1,7,11,9,0,6,0,4,12,10,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step233370 : Forces 13 101 12 [1,7,11,9,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step328346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328347⟩, True.intro⟩, step328348⟩, True.intro⟩, step328349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328350 : Forces 13 101 13 [1,7,0,9,11,6,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step328351 : Forces 13 101 13 [1,7,12,9,11,6,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step428175 : Forces 13 101 15 [1,7,0,9,11,6,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428176 : Forces 13 101 15 [1,7,14,9,11,6,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step428177 : Forces 13 101 15 [1,7,0,9,11,6,12,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step394027 : Forces 13 101 14 [1,7,0,9,11,6,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328352 : Forces 13 101 13 [1,7,0,9,11,6,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step394027
  decide +kernel

theorem step328353 : Forces 13 101 13 [1,7,0,9,11,6,0,4,12,10,3,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step233371 : Forces 13 101 12 [1,7,0,9,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step328350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328352⟩, True.intro⟩, step328353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233372 : Forces 13 101 12 [1,7,0,9,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step233373 : Forces 13 101 12 [1,7,0,9,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152658 : Forces 13 101 11 [1,7,0,9,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step233369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233370⟩, True.intro⟩, step233371⟩, True.intro⟩, step233372⟩, True.intro⟩, step233373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89754 : Forces 13 101 10 [1,7,0,9,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152654⟩, True.intro⟩, step152655⟩, True.intro⟩, step152656⟩, True.intro⟩, step152657⟩, step152658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152659 : Forces 13 101 11 [1,7,0,0,9,6,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step233374 : Forces 13 101 12 [1,7,10,0,9,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step328354 : Forces 13 101 13 [1,7,10,11,9,6,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step328355 : Forces 13 101 13 [1,7,10,11,9,6,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step394028 : Forces 13 101 14 [1,7,10,11,9,6,0,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394029 : Forces 13 101 14 [1,7,10,11,9,6,13,4,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step394030 : Forces 13 101 14 [1,7,10,11,9,6,0,4,12,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step328356 : Forces 13 101 13 [1,7,10,11,9,6,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step394028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394029⟩, True.intro⟩, True.intro⟩, step394030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328357 : Forces 13 101 13 [1,7,10,11,9,6,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233375 : Forces 13 101 12 [1,7,10,11,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328355⟩, True.intro⟩, step328356⟩, step328357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233376 : Forces 13 101 12 [1,7,10,0,9,6,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233377 : Forces 13 101 12 [1,7,10,0,9,6,0,4,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step328358 : Forces 13 101 13 [1,7,10,0,9,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step394031 : Forces 13 101 14 [1,7,10,12,9,6,0,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step394032 : Forces 13 101 14 [1,7,10,12,9,6,13,4,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step394033 : Forces 13 101 14 [1,7,10,12,9,6,0,4,13,11,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step328359 : Forces 13 101 13 [1,7,10,12,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step394031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394032⟩, True.intro⟩, step394033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328360 : Forces 13 101 13 [1,7,10,0,9,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328361 : Forces 13 101 13 [1,7,10,0,9,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233378 : Forces 13 101 12 [1,7,10,0,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328359⟩, True.intro⟩, True.intro⟩, step328360⟩, True.intro⟩, step328361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152660 : Forces 13 101 11 [1,7,10,0,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233375⟩, True.intro⟩, True.intro⟩, step233376⟩, True.intro⟩, step233377⟩, step233378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233379 : Forces 13 101 12 [1,7,0,10,9,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233380 : Forces 13 101 12 [1,7,11,10,9,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step233381 : Forces 13 101 12 [1,7,0,10,9,6,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233382 : Forces 13 101 12 [1,7,0,10,9,6,0,4,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step328362 : Forces 13 101 13 [1,7,0,10,9,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step328363 : Forces 13 101 13 [1,7,12,10,9,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step328364 : Forces 13 101 13 [1,7,0,10,9,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328365 : Forces 13 101 13 [1,7,0,10,9,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233383 : Forces 13 101 12 [1,7,0,10,9,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328364⟩, True.intro⟩, step328365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152661 : Forces 13 101 11 [1,7,0,10,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233381⟩, True.intro⟩, step233382⟩, step233383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233384 : Forces 13 101 12 [1,7,0,0,9,6,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step328366 : Forces 13 101 13 [1,7,11,0,9,6,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step394034 : Forces 13 101 14 [1,7,11,12,9,6,10,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step394035 : Forces 13 101 14 [1,7,11,12,9,6,10,4,13,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step394036 : Forces 13 101 14 [1,7,11,12,9,6,10,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328367 : Forces 13 101 13 [1,7,11,12,9,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step394034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394035⟩, step394036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328368 : Forces 13 101 13 [1,7,11,0,9,6,10,4,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step328369 : Forces 13 101 13 [1,7,11,0,9,6,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step233385 : Forces 13 101 12 [1,7,11,0,9,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328368⟩, step328369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233386 : Forces 13 101 12 [1,7,0,11,9,6,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step233387 : Forces 13 101 12 [1,7,0,0,9,6,10,4,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step233388 : Forces 13 101 12 [1,7,0,0,9,6,10,4,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step152662 : Forces 13 101 11 [1,7,0,0,9,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233385⟩, step233386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233387⟩, step233388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233389 : Forces 13 101 12 [1,7,0,0,9,6,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step328370 : Forces 13 101 13 [1,7,11,0,9,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394037 : Forces 13 101 14 [1,7,11,12,9,6,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394038 : Forces 13 101 14 [1,7,11,12,9,6,13,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step394039 : Forces 13 101 14 [1,7,11,12,9,6,0,4,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328371 : Forces 13 101 13 [1,7,11,12,9,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step394037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394038⟩, True.intro⟩, True.intro⟩, step394039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328372 : Forces 13 101 13 [1,7,11,0,9,6,12,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328373 : Forces 13 101 13 [1,7,11,0,9,6,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step233390 : Forces 13 101 12 [1,7,11,0,9,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328371⟩, True.intro⟩, True.intro⟩, step328372⟩, True.intro⟩, True.intro⟩, step328373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328374 : Forces 13 101 13 [1,7,0,11,9,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328375 : Forces 13 101 13 [1,7,12,11,9,6,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step328376 : Forces 13 101 13 [1,7,0,11,9,6,12,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step328377 : Forces 13 101 13 [1,7,0,11,9,6,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step233391 : Forces 13 101 12 [1,7,0,11,9,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328376⟩, True.intro⟩, True.intro⟩, step328377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233392 : Forces 13 101 12 [1,7,0,0,9,6,11,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233393 : Forces 13 101 12 [1,7,0,0,9,6,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152663 : Forces 13 101 11 [1,7,0,0,9,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233390⟩, step233391⟩, True.intro⟩, True.intro⟩, step233392⟩, True.intro⟩, True.intro⟩, step233393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152664 : Forces 13 101 11 [1,7,0,0,9,6,0,4,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89755 : Forces 13 101 10 [1,7,0,0,9,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152660⟩, step152661⟩, True.intro⟩, True.intro⟩, step152662⟩, True.intro⟩, step152663⟩, step152664⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
