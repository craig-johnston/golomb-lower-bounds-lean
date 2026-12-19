import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39364 : Forces 13 101 9 [1,0,0,0,4,0,6,3,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step39365 : Forces 13 101 9 [1,8,0,0,4,0,6,3,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step142934 : Forces 13 101 11 [1,0,8,0,4,0,6,3,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step314224 : Forces 13 101 13 [1,10,8,0,4,0,6,3,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step384731 : Forces 13 101 14 [1,10,8,12,4,0,6,3,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384732 : Forces 13 101 14 [1,10,8,12,4,13,6,3,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step384733 : Forces 13 101 14 [1,10,8,12,4,0,6,3,13,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step384734 : Forces 13 101 14 [1,10,8,12,4,0,6,3,0,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step314225 : Forces 13 101 13 [1,10,8,12,4,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step384731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384732⟩, True.intro⟩, True.intro⟩, step384733⟩, step384734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314226 : Forces 13 101 13 [1,10,8,0,4,12,6,3,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step314227 : Forces 13 101 13 [1,10,8,0,4,0,6,3,12,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e54931488c41852082902)] ?_
  decide +kernel

theorem step314228 : Forces 13 101 13 [1,10,8,0,4,0,6,3,0,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step220944 : Forces 13 101 12 [1,10,8,0,4,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step314224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314225⟩, True.intro⟩, step314226⟩, True.intro⟩, True.intro⟩, step314227⟩, step314228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142935 : Forces 13 101 11 [1,10,8,0,4,0,6,3,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step220944
  decide +kernel

theorem step142936 : Forces 13 101 11 [1,0,8,10,4,0,6,3,0,0,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step142937 : Forces 13 101 11 [1,0,8,0,4,10,6,3,0,0,5,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c4a0624e2d2612929120831a3082),(1765,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step142938 : Forces 13 101 11 [1,0,8,0,4,0,6,3,10,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x19314918a40c51c992628f1883162882),(666,p 0xc52888c628b10830e1882)] ?_
  decide +kernel

theorem step220945 : Forces 13 101 12 [1,0,8,0,4,0,6,3,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step384735 : Forces 13 101 14 [1,11,8,0,4,0,6,3,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384736 : Forces 13 101 14 [1,11,8,13,4,0,6,3,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step384737 : Forces 13 101 14 [1,11,8,0,4,13,6,3,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step384738 : Forces 13 101 14 [1,11,8,0,4,0,6,3,13,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step314229 : Forces 13 101 13 [1,11,8,0,4,0,6,3,0,10,5,2] [] Required := by
  refine splitGap ?_ step384735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384736⟩, True.intro⟩, step384737⟩, True.intro⟩, True.intro⟩, step384738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220946 : Forces 13 101 12 [1,11,8,0,4,0,6,3,0,10,5,2] [] Required := by
  refine advance 0 2 ?_ step314229
  decide +kernel

theorem step220947 : Forces 13 101 12 [1,0,8,11,4,0,6,3,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step220948 : Forces 13 101 12 [1,0,8,0,4,11,6,3,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220949 : Forces 13 101 12 [1,0,8,0,4,0,6,3,11,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step142939 : Forces 13 101 11 [1,0,8,0,4,0,6,3,0,10,5,2] [] Required := by
  refine splitGap ?_ step220945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step220946⟩, True.intro⟩, step220947⟩, True.intro⟩, step220948⟩, True.intro⟩, True.intro⟩, step220949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82130 : Forces 13 101 10 [1,0,8,0,4,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step142934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142935⟩, True.intro⟩, step142936⟩, True.intro⟩, step142937⟩, True.intro⟩, True.intro⟩, step142938⟩, step142939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39366 : Forces 13 101 9 [1,0,8,0,4,0,6,3,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step82130
  decide +kernel

theorem step39367 : Forces 13 101 9 [1,0,0,8,4,0,6,3,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x32c98940c49c99062883107962882),(1,p 0x32c94940949c89062883105962882),(2,p 0xa52838a1082)] ?_
  decide +kernel

theorem step39368 : Forces 13 101 9 [1,0,0,0,4,8,6,3,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step39369 : Forces 13 101 9 [1,0,0,0,4,0,6,3,8,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0x326292314818a39930c52689e3882),(686,p 0x326292314818a39324c51e6962882),(1569,p 0x38a1082)] ?_
  decide +kernel

theorem step39370 : Forces 13 101 9 [1,0,0,0,4,0,6,3,0,8,5,2] [] Required := by
  refine priced 9999 [(91,p 0x19312818939320c5227962882),(636,p 0x19312818939320c5226962882),(273,p 0x99294111cc51648e1882),(182,p 0xf18c51638a1082),(1363,p 0x38a1082)] ?_
  decide +kernel

theorem step17712 : Forces 13 101 8 [1,0,0,0,4,0,6,3,0,0,5,2] [] Required := by
  refine splitGap ?_ step39364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39365⟩, step39366⟩, step39367⟩, True.intro⟩, step39368⟩, True.intro⟩, True.intro⟩, step39369⟩, step39370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8208 : Forces 13 101 7 [1,0,0,0,4,0,6,3,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17712
  decide +kernel

theorem step8209 : Forces 13 101 7 [1,0,0,0,4,0,0,3,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step39371 : Forces 13 101 9 [1,0,0,0,4,0,0,3,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step142940 : Forces 13 101 11 [1,8,0,0,4,0,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step142941 : Forces 13 101 11 [1,8,10,0,4,0,0,3,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step142942 : Forces 13 101 11 [1,8,0,10,4,0,0,3,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98941344831431882c518828c2),(1,p 0x992941134631418c6),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step314230 : Forces 13 101 13 [1,8,0,0,4,10,0,3,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step440320 : Forces 13 101 16 [1,8,12,0,4,10,0,3,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447722 : Forces 13 101 17 [1,8,12,15,4,10,0,3,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447723 : Forces 13 101 17 [1,8,12,15,4,10,16,3,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step447724 : Forces 13 101 17 [1,8,12,15,4,10,0,3,16,6,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440321 : Forces 13 101 16 [1,8,12,15,4,10,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step447722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447723⟩, True.intro⟩, step447724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447725 : Forces 13 101 17 [1,8,12,0,4,10,15,3,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447726 : Forces 13 101 17 [1,8,12,16,4,10,15,3,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step447727 : Forces 13 101 17 [1,8,12,0,4,10,15,3,16,6,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step440322 : Forces 13 101 16 [1,8,12,0,4,10,15,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step447725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440323 : Forces 13 101 16 [1,8,12,0,4,10,0,3,15,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step422416 : Forces 13 101 15 [1,8,12,0,4,10,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step440320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440321⟩, True.intro⟩, True.intro⟩, step440322⟩, True.intro⟩, step440323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384739 : Forces 13 101 14 [1,8,12,0,4,10,0,3,0,6,5,2] [] Required := by
  refine advance 4 6 ?_ step422416
  decide +kernel

theorem step314231 : Forces 13 101 13 [1,8,12,0,4,10,0,3,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step384739
  decide +kernel

theorem step314232 : Forces 13 101 13 [1,8,0,12,4,10,0,3,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step314233 : Forces 13 101 13 [1,8,0,0,4,10,12,3,0,6,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x19312812938d2c318818c2),(4445,p 0x1218c6)] ?_
  decide +kernel

theorem step314234 : Forces 13 101 13 [1,8,0,0,4,10,0,3,12,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step220950 : Forces 13 101 12 [1,8,0,0,4,10,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step314230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314231⟩, step314232⟩, True.intro⟩, True.intro⟩, step314233⟩, True.intro⟩, step314234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142943 : Forces 13 101 11 [1,8,0,0,4,10,0,3,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step220950
  decide +kernel

theorem step142944 : Forces 13 101 11 [1,8,0,0,4,0,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step142945 : Forces 13 101 11 [1,8,0,0,4,0,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82131 : Forces 13 101 10 [1,8,0,0,4,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step142940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142941⟩, step142942⟩, True.intro⟩, step142943⟩, step142944⟩, True.intro⟩, step142945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39372 : Forces 13 101 9 [1,8,0,0,4,0,0,3,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step82131
  decide +kernel

theorem step82132 : Forces 13 101 10 [1,0,8,0,4,0,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82133 : Forces 13 101 10 [1,9,8,0,4,0,0,3,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step82134 : Forces 13 101 10 [1,0,8,9,4,0,0,3,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step82135 : Forces 13 101 10 [1,0,8,0,4,9,0,3,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step142946 : Forces 13 101 11 [1,0,8,0,4,0,9,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142947 : Forces 13 101 11 [1,10,8,0,4,0,9,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142948 : Forces 13 101 11 [1,0,8,10,4,0,9,3,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60a1082),(1428,p 0xa1082)] ?_
  decide +kernel

theorem step142949 : Forces 13 101 11 [1,0,8,0,4,10,9,3,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0xa94940b14830e1882)] ?_
  decide +kernel

theorem step142950 : Forces 13 101 11 [1,0,8,0,4,0,9,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82136 : Forces 13 101 10 [1,0,8,0,4,0,9,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step142946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142947⟩, True.intro⟩, step142948⟩, True.intro⟩, step142949⟩, True.intro⟩, True.intro⟩, step142950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82137 : Forces 13 101 10 [1,0,8,0,4,0,0,3,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39373 : Forces 13 101 9 [1,0,8,0,4,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step82132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82133⟩, True.intro⟩, step82134⟩, True.intro⟩, step82135⟩, step82136⟩, True.intro⟩, step82137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39374 : Forces 13 101 9 [1,0,0,8,4,0,0,3,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1931282a89062883106962882)] ?_
  decide +kernel

theorem step82138 : Forces 13 101 10 [1,0,0,0,4,8,0,3,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step82139 : Forces 13 101 10 [1,9,0,0,4,8,0,3,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0xc98941120e610728d2c318818c2),(2,p 0x1ce71218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step142951 : Forces 13 101 11 [1,0,9,0,4,8,0,3,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step142952 : Forces 13 101 11 [1,10,9,0,4,8,0,3,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step142953 : Forces 13 101 11 [1,0,9,10,4,8,0,3,0,6,5,2] [] Required := by
  refine priced 10001 [(335,p 0x3262504c939841ca20e41a3082),(439,p 0x1931282649cc20e5122082),(105,p 0x1931282241cc20e5122082),(167,p 0xa92941120e6122082),(460,p 0x992941120e60e1882),(272,p 0xa1082)] ?_
  decide +kernel

theorem step142954 : Forces 13 101 11 [1,0,9,0,4,8,10,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step142955 : Forces 13 101 11 [1,0,9,0,4,8,0,3,10,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82140 : Forces 13 101 10 [1,0,9,0,4,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step142951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142952⟩, True.intro⟩, step142953⟩, True.intro⟩, True.intro⟩, step142954⟩, True.intro⟩, step142955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82141 : Forces 13 101 10 [1,0,0,9,4,8,0,3,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step82142 : Forces 13 101 10 [1,0,0,0,4,8,9,3,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step82143 : Forces 13 101 10 [1,0,0,0,4,8,0,3,9,6,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step39375 : Forces 13 101 9 [1,0,0,0,4,8,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step82138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82139⟩, step82140⟩, step82141⟩, True.intro⟩, True.intro⟩, step82142⟩, True.intro⟩, step82143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39376 : Forces 13 101 9 [1,0,0,0,4,0,8,3,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39377 : Forces 13 101 9 [1,0,0,0,4,0,0,3,8,6,5,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17713 : Forces 13 101 8 [1,0,0,0,4,0,0,3,0,6,5,2] [] Required := by
  refine splitGap ?_ step39371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39372⟩, step39373⟩, step39374⟩, True.intro⟩, step39375⟩, step39376⟩, True.intro⟩, step39377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8210 : Forces 13 101 7 [1,0,0,0,4,0,0,3,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step17713
  decide +kernel

theorem step3153 : Forces 13 101 6 [1,0,0,0,0,4,0,3,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step17714 : Forces 13 101 8 [1,5,0,0,0,4,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step39378 : Forces 13 101 9 [1,5,7,0,0,4,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step39379 : Forces 13 101 9 [1,5,7,8,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step39380 : Forces 13 101 9 [1,5,7,0,8,4,0,3,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step39381 : Forces 13 101 9 [1,5,7,0,0,4,8,3,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step82144 : Forces 13 101 10 [1,5,7,0,0,4,0,3,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step82145 : Forces 13 101 10 [1,5,7,9,0,4,0,3,8,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step82146 : Forces 13 101 10 [1,5,7,0,9,4,0,3,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step82147 : Forces 13 101 10 [1,5,7,0,0,4,9,3,8,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82148 : Forces 13 101 10 [1,5,7,0,0,4,0,3,8,9,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316918b41528e62268c41862083102),(454,p 0x3262d4316918b41524e61e68a41842082102),(455,p 0x3262d44483986922106),(454,p 0x316b1a2108)] ?_
  decide +kernel

theorem step82149 : Forces 13 101 10 [1,5,7,0,0,4,0,3,8,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step39382 : Forces 13 101 9 [1,5,7,0,0,4,0,3,8,0,0,2] [] Required := by
  refine splitGap ?_ step82144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82145⟩, step82146⟩, True.intro⟩, step82147⟩, True.intro⟩, True.intro⟩, step82148⟩, step82149⟩, True.intro⟩
  decide +kernel

theorem step82150 : Forces 13 101 10 [1,5,7,0,0,4,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82151 : Forces 13 101 10 [1,5,7,9,0,4,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82152 : Forces 13 101 10 [1,5,7,0,9,4,0,3,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step82153 : Forces 13 101 10 [1,5,7,0,0,4,9,3,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82154 : Forces 13 101 10 [1,5,7,0,0,4,0,3,9,8,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step142956 : Forces 13 101 11 [1,5,7,0,0,4,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step142957 : Forces 13 101 11 [1,5,7,10,0,4,0,3,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step440324 : Forces 13 101 16 [1,5,7,0,10,4,0,3,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447728 : Forces 13 101 17 [1,5,7,15,10,4,0,3,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447729 : Forces 13 101 17 [1,5,7,15,10,4,16,3,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step447730 : Forces 13 101 17 [1,5,7,15,10,4,0,3,16,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440325 : Forces 13 101 16 [1,5,7,15,10,4,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step447728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447729⟩, True.intro⟩, step447730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440326 : Forces 13 101 16 [1,5,7,0,10,4,15,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step447731 : Forces 13 101 17 [1,5,7,0,10,4,0,3,15,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447732 : Forces 13 101 17 [1,5,7,16,10,4,0,3,15,8,9,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step447733 : Forces 13 101 17 [1,5,7,0,10,4,16,3,15,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step440327 : Forces 13 101 16 [1,5,7,0,10,4,0,3,15,8,9,2] [] Required := by
  refine splitGap ?_ step447731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447732⟩, True.intro⟩, True.intro⟩, step447733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422417 : Forces 13 101 15 [1,5,7,0,10,4,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step440324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440325⟩, True.intro⟩, True.intro⟩, step440326⟩, True.intro⟩, step440327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384740 : Forces 13 101 14 [1,5,7,0,10,4,0,3,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step422417
  decide +kernel

theorem step314235 : Forces 13 101 13 [1,5,7,0,10,4,0,3,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step384740
  decide +kernel

theorem step220951 : Forces 13 101 12 [1,5,7,0,10,4,0,3,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step314235
  decide +kernel

theorem step142958 : Forces 13 101 11 [1,5,7,0,10,4,0,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step220951
  decide +kernel

theorem step142959 : Forces 13 101 11 [1,5,7,0,0,4,10,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step142960 : Forces 13 101 11 [1,5,7,0,0,4,0,3,10,8,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step82155 : Forces 13 101 10 [1,5,7,0,0,4,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step142956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142957⟩, step142958⟩, True.intro⟩, step142959⟩, True.intro⟩, step142960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39383 : Forces 13 101 9 [1,5,7,0,0,4,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step82150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82151⟩, step82152⟩, True.intro⟩, step82153⟩, True.intro⟩, step82154⟩, True.intro⟩, step82155⟩, True.intro⟩
  decide +kernel

theorem step82156 : Forces 13 101 10 [1,5,7,0,0,4,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step82157 : Forces 13 101 10 [1,5,7,9,0,4,0,3,0,0,8,2] [] Required := by
  refine priced 9999 [(175,p 0x1964c4a0a92731120a40c51862883142),(527,p 0x65529282649cc3462902946),(702,p 0x32a94941120e61a3148),(526,p 0x32a92941120e61a3148),(526,p 0x4a52)] ?_
  decide +kernel

theorem step82158 : Forces 13 101 10 [1,5,7,0,9,4,0,3,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step82159 : Forces 13 101 10 [1,5,7,0,0,4,9,3,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82160 : Forces 13 101 10 [1,5,7,0,0,4,0,3,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step220952 : Forces 13 101 12 [1,5,7,0,0,4,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step220953 : Forces 13 101 12 [1,5,7,11,0,4,0,3,0,9,8,2] [] Required := by
  refine priced 10000 [(1667,p 0xa9494111ce61a2948),(1666,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422418 : Forces 13 101 15 [1,5,7,0,11,4,0,3,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447734 : Forces 13 101 17 [1,5,7,14,11,4,0,3,0,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447735 : Forces 13 101 17 [1,5,7,14,11,4,16,3,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step447736 : Forces 13 101 17 [1,5,7,14,11,4,0,3,16,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440328 : Forces 13 101 16 [1,5,7,14,11,4,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step447734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447735⟩, True.intro⟩, step447736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422419 : Forces 13 101 15 [1,5,7,14,11,4,0,3,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step440328
  decide +kernel

theorem step422420 : Forces 13 101 15 [1,5,7,0,11,4,14,3,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step422421 : Forces 13 101 15 [1,5,7,0,11,4,0,3,14,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384741 : Forces 13 101 14 [1,5,7,0,11,4,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step422418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422419⟩, True.intro⟩, True.intro⟩, step422420⟩, True.intro⟩, step422421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314236 : Forces 13 101 13 [1,5,7,0,11,4,0,3,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step384741
  decide +kernel

theorem step220954 : Forces 13 101 12 [1,5,7,0,11,4,0,3,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step314236
  decide +kernel

theorem step220955 : Forces 13 101 12 [1,5,7,0,0,4,11,3,0,9,8,2] [] Required := by
  refine priced 5 [(1,p 0x5494a06962106),(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step220956 : Forces 13 101 12 [1,5,7,0,0,4,0,3,11,9,8,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e58841842082102),(1111,p 0x111ce61a2108),(3334,p 0x162108)] ?_
  decide +kernel

theorem step142961 : Forces 13 101 11 [1,5,7,0,0,4,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step220952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220953⟩, step220954⟩, True.intro⟩, step220955⟩, True.intro⟩, step220956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82161 : Forces 13 101 10 [1,5,7,0,0,4,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step142961
  decide +kernel

theorem step39384 : Forces 13 101 9 [1,5,7,0,0,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step82156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82157⟩, step82158⟩, True.intro⟩, step82159⟩, True.intro⟩, step82160⟩, step82161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17715 : Forces 13 101 8 [1,5,7,0,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39379⟩, step39380⟩, True.intro⟩, step39381⟩, True.intro⟩, step39382⟩, step39383⟩, step39384⟩, True.intro⟩
  decide +kernel

theorem step39385 : Forces 13 101 9 [1,5,0,7,0,4,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step39386 : Forces 13 101 9 [1,5,8,7,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step39387 : Forces 13 101 9 [1,5,0,7,8,4,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step39388 : Forces 13 101 9 [1,5,0,7,0,4,8,3,0,0,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x65954a4a04a4e252622314824418820c2),(1666,p 0x325294)] ?_
  decide +kernel

theorem step82162 : Forces 13 101 10 [1,5,0,7,0,4,0,3,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82163 : Forces 13 101 10 [1,5,9,7,0,4,0,3,8,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step82164 : Forces 13 101 10 [1,5,0,7,9,4,0,3,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step82165 : Forces 13 101 10 [1,5,0,7,0,4,9,3,8,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step82166 : Forces 13 101 10 [1,5,0,7,0,4,0,3,8,9,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step82167 : Forces 13 101 10 [1,5,0,7,0,4,0,3,8,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step39389 : Forces 13 101 9 [1,5,0,7,0,4,0,3,8,0,0,2] [] Required := by
  refine splitGap ?_ step82162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82163⟩, True.intro⟩, step82164⟩, True.intro⟩, step82165⟩, True.intro⟩, True.intro⟩, step82166⟩, step82167⟩, True.intro⟩
  decide +kernel

theorem step82168 : Forces 13 101 10 [1,5,0,7,0,4,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82169 : Forces 13 101 10 [1,5,9,7,0,4,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82170 : Forces 13 101 10 [1,5,0,7,9,4,0,3,0,8,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142962 : Forces 13 101 11 [1,5,0,7,0,4,9,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142963 : Forces 13 101 11 [1,5,10,7,0,4,9,3,0,8,0,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step142964 : Forces 13 101 11 [1,5,0,7,10,4,9,3,0,8,0,2] [] Required := by
  refine priced 9993 [(265,p 0x19316a326250312718930a4944a4844818840c2),(177,p 0xc98b519312818938a4984a4a34518828c2),(1151,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step142965 : Forces 13 101 11 [1,5,0,7,0,4,9,3,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step142966 : Forces 13 101 11 [1,5,0,7,0,4,9,3,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82171 : Forces 13 101 10 [1,5,0,7,0,4,9,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142963⟩, True.intro⟩, step142964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142965⟩, True.intro⟩, step142966⟩, True.intro⟩
  decide +kernel

theorem step82172 : Forces 13 101 10 [1,5,0,7,0,4,0,3,9,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142967 : Forces 13 101 11 [1,5,0,7,0,4,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142968 : Forces 13 101 11 [1,5,10,7,0,4,0,3,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step142969 : Forces 13 101 11 [1,5,0,7,10,4,0,3,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142970 : Forces 13 101 11 [1,5,0,7,0,4,10,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step142971 : Forces 13 101 11 [1,5,0,7,0,4,0,3,10,8,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step82173 : Forces 13 101 10 [1,5,0,7,0,4,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step142967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142968⟩, True.intro⟩, step142969⟩, True.intro⟩, step142970⟩, True.intro⟩, step142971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39390 : Forces 13 101 9 [1,5,0,7,0,4,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step82168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82169⟩, True.intro⟩, step82170⟩, True.intro⟩, step82171⟩, True.intro⟩, step82172⟩, True.intro⟩, step82173⟩, True.intro⟩
  decide +kernel

theorem step82174 : Forces 13 101 10 [1,5,0,7,0,4,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82175 : Forces 13 101 10 [1,5,9,7,0,4,0,3,0,0,8,2] [] Required := by
  refine priced 9999 [(175,p 0x1964c4a0a92731120a40c51862883142),(527,p 0x65529282649cc3462902946),(702,p 0x32a94941120e61a3148),(526,p 0x32a92941120e61a3148),(526,p 0x4a52)] ?_
  decide +kernel

theorem step82176 : Forces 13 101 10 [1,5,0,7,9,4,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step220957 : Forces 13 101 12 [1,5,0,7,0,4,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220958 : Forces 13 101 12 [1,5,11,7,0,4,9,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step220959 : Forces 13 101 12 [1,5,0,7,11,4,9,3,0,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0x65931281493894984a4a34618830c2),(454,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step220960 : Forces 13 101 12 [1,5,0,7,0,4,9,3,11,0,8,2] [] Required := by
  refine priced 10006 [(273,p 0xc98a48c520628e294626494834618830c2),(182,p 0xc98a48c520628e294626414834518828c2),(818,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step422422 : Forces 13 101 15 [1,5,0,7,0,4,9,3,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422423 : Forces 13 101 15 [1,5,14,7,0,4,9,3,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step422424 : Forces 13 101 15 [1,5,0,7,14,4,9,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step422425 : Forces 13 101 15 [1,5,0,7,0,4,9,3,14,11,8,2] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step384742 : Forces 13 101 14 [1,5,0,7,0,4,9,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step422422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422423⟩, True.intro⟩, step422424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314237 : Forces 13 101 13 [1,5,0,7,0,4,9,3,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step384742
  decide +kernel

theorem step220961 : Forces 13 101 12 [1,5,0,7,0,4,9,3,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step314237
  decide +kernel

theorem step142972 : Forces 13 101 11 [1,5,0,7,0,4,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step220957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220958⟩, True.intro⟩, step220959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220960⟩, step220961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82177 : Forces 13 101 10 [1,5,0,7,0,4,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142972
  decide +kernel

theorem step220962 : Forces 13 101 12 [1,5,0,7,0,4,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step384743 : Forces 13 101 14 [1,5,11,7,0,4,0,3,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step384744 : Forces 13 101 14 [1,5,11,7,13,4,0,3,9,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step384745 : Forces 13 101 14 [1,5,11,7,0,4,13,3,9,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step384746 : Forces 13 101 14 [1,5,11,7,0,4,0,3,9,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step314238 : Forces 13 101 13 [1,5,11,7,0,4,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step384743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384744⟩, True.intro⟩, step384745⟩, True.intro⟩, True.intro⟩, step384746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220963 : Forces 13 101 12 [1,5,11,7,0,4,0,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step314238
  decide +kernel

theorem step220964 : Forces 13 101 12 [1,5,0,7,11,4,0,3,9,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730839441c834518828c2)] ?_
  decide +kernel

theorem step220965 : Forces 13 101 12 [1,5,0,7,0,4,11,3,9,0,8,2] [] Required := by
  refine priced 10006 [(273,p 0xc98a48c520628e294626494834618830c2),(182,p 0xc98a48c520628e294626414834518828c2),(818,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step220966 : Forces 13 101 12 [1,5,0,7,0,4,0,3,9,11,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step142973 : Forces 13 101 11 [1,5,0,7,0,4,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step220962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220963⟩, True.intro⟩, step220964⟩, True.intro⟩, step220965⟩, True.intro⟩, True.intro⟩, step220966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82178 : Forces 13 101 10 [1,5,0,7,0,4,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142973
  decide +kernel

theorem step220967 : Forces 13 101 12 [1,5,0,7,0,4,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220968 : Forces 13 101 12 [1,5,11,7,0,4,0,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step314239 : Forces 13 101 13 [1,5,0,7,11,4,0,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314240 : Forces 13 101 13 [1,5,12,7,11,4,0,3,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step314241 : Forces 13 101 13 [1,5,0,7,11,4,12,3,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step314242 : Forces 13 101 13 [1,5,0,7,11,4,0,3,12,9,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step220969 : Forces 13 101 12 [1,5,0,7,11,4,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step314239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314241⟩, True.intro⟩, step314242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314243 : Forces 13 101 13 [1,5,0,7,0,4,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314244 : Forces 13 101 13 [1,5,12,7,0,4,11,3,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step314245 : Forces 13 101 13 [1,5,0,7,12,4,11,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step314246 : Forces 13 101 13 [1,5,0,7,0,4,11,3,12,9,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step220970 : Forces 13 101 12 [1,5,0,7,0,4,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step314243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314244⟩, True.intro⟩, step314245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314247 : Forces 13 101 13 [1,5,0,7,0,4,0,3,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314248 : Forces 13 101 13 [1,5,12,7,0,4,0,3,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step314249 : Forces 13 101 13 [1,5,0,7,12,4,0,3,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step314250 : Forces 13 101 13 [1,5,0,7,0,4,12,3,11,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step220971 : Forces 13 101 12 [1,5,0,7,0,4,0,3,11,9,8,2] [] Required := by
  refine splitGap ?_ step314247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314248⟩, True.intro⟩, step314249⟩, True.intro⟩, step314250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142974 : Forces 13 101 11 [1,5,0,7,0,4,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step220967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220968⟩, True.intro⟩, step220969⟩, True.intro⟩, step220970⟩, True.intro⟩, step220971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82179 : Forces 13 101 10 [1,5,0,7,0,4,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step142974
  decide +kernel

theorem step39391 : Forces 13 101 9 [1,5,0,7,0,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step82174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82175⟩, True.intro⟩, step82176⟩, True.intro⟩, step82177⟩, True.intro⟩, step82178⟩, step82179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17716 : Forces 13 101 8 [1,5,0,7,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39386⟩, True.intro⟩, step39387⟩, True.intro⟩, step39388⟩, True.intro⟩, step39389⟩, step39390⟩, step39391⟩, True.intro⟩
  decide +kernel

end Pure13L101
