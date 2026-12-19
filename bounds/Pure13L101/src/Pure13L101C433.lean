import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28094 : Forces 13 101 9 [1,4,0,0,0,0,0,2,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step28095 : Forces 13 101 9 [1,4,8,0,0,0,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step112835 : Forces 13 101 11 [1,4,0,8,0,0,0,2,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step112836 : Forces 13 101 11 [1,4,10,8,0,0,0,2,0,7,6,3] [] Required := by
  refine priced 9999 [(588,p 0x3262504d13462902946),(2353,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step180469 : Forces 13 101 12 [1,4,0,8,10,0,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180470 : Forces 13 101 12 [1,4,11,8,10,0,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268407 : Forces 13 101 13 [1,4,0,8,10,11,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268408 : Forces 13 101 13 [1,4,12,8,10,11,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433935 : Forces 13 101 16 [1,4,0,8,10,11,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433936 : Forces 13 101 16 [1,4,15,8,10,11,12,2,0,7,6,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step433937 : Forces 13 101 16 [1,4,0,8,10,11,12,2,15,7,6,3] [] Required := by
  refine collision 4 7 7 12 33 ?_
  decide +kernel

theorem step408325 : Forces 13 101 15 [1,4,0,8,10,11,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357911 : Forces 13 101 14 [1,4,0,8,10,11,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step408325
  decide +kernel

theorem step268409 : Forces 13 101 13 [1,4,0,8,10,11,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357911
  decide +kernel

theorem step268410 : Forces 13 101 13 [1,4,0,8,10,11,0,2,12,7,6,3] [] Required := by
  refine collision 4 6 7 10 21 ?_
  decide +kernel

theorem step180471 : Forces 13 101 12 [1,4,0,8,10,11,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step268407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268409⟩, True.intro⟩, step268410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180472 : Forces 13 101 12 [1,4,0,8,10,0,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180473 : Forces 13 101 12 [1,4,0,8,10,0,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112837 : Forces 13 101 11 [1,4,0,8,10,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180470⟩, True.intro⟩, True.intro⟩, step180471⟩, step180472⟩, True.intro⟩, step180473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180474 : Forces 13 101 12 [1,4,0,8,0,10,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180475 : Forces 13 101 12 [1,4,11,8,0,10,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268411 : Forces 13 101 13 [1,4,0,8,11,10,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268412 : Forces 13 101 13 [1,4,12,8,11,10,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433938 : Forces 13 101 16 [1,4,0,8,11,10,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433939 : Forces 13 101 16 [1,4,15,8,11,10,12,2,0,7,6,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step433940 : Forces 13 101 16 [1,4,0,8,11,10,12,2,15,7,6,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step408326 : Forces 13 101 15 [1,4,0,8,11,10,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357912 : Forces 13 101 14 [1,4,0,8,11,10,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step408326
  decide +kernel

theorem step268413 : Forces 13 101 13 [1,4,0,8,11,10,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357912
  decide +kernel

theorem step268414 : Forces 13 101 13 [1,4,0,8,11,10,0,2,12,7,6,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step180476 : Forces 13 101 12 [1,4,0,8,11,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step268411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268413⟩, True.intro⟩, step268414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180477 : Forces 13 101 12 [1,4,0,8,0,10,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180478 : Forces 13 101 12 [1,4,0,8,0,10,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112838 : Forces 13 101 11 [1,4,0,8,0,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180475⟩, True.intro⟩, step180476⟩, True.intro⟩, step180477⟩, True.intro⟩, step180478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180479 : Forces 13 101 12 [1,4,0,8,0,0,10,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180480 : Forces 13 101 12 [1,4,11,8,0,0,10,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step408327 : Forces 13 101 15 [1,4,0,8,11,0,10,2,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408328 : Forces 13 101 15 [1,4,14,8,11,0,10,2,0,7,6,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step433941 : Forces 13 101 16 [1,4,0,8,11,14,10,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433942 : Forces 13 101 16 [1,4,15,8,11,14,10,2,0,7,6,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step433943 : Forces 13 101 16 [1,4,0,8,11,14,10,2,15,7,6,3] [] Required := by
  refine collision 3 6 7 12 33 ?_
  decide +kernel

theorem step408329 : Forces 13 101 15 [1,4,0,8,11,14,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408330 : Forces 13 101 15 [1,4,0,8,11,0,10,2,14,7,6,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357913 : Forces 13 101 14 [1,4,0,8,11,0,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step408327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408328⟩, True.intro⟩, True.intro⟩, step408329⟩, True.intro⟩, True.intro⟩, step408330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268415 : Forces 13 101 13 [1,4,0,8,11,0,10,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357913
  decide +kernel

theorem step180481 : Forces 13 101 12 [1,4,0,8,11,0,10,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step268415
  decide +kernel

theorem step408331 : Forces 13 101 15 [1,4,0,8,0,11,10,2,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step433944 : Forces 13 101 16 [1,4,14,8,0,11,10,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step433945 : Forces 13 101 16 [1,4,14,8,15,11,10,2,0,7,6,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step433946 : Forces 13 101 16 [1,4,14,8,0,11,10,2,15,7,6,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step408332 : Forces 13 101 15 [1,4,14,8,0,11,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433947 : Forces 13 101 16 [1,4,0,8,14,11,10,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433948 : Forces 13 101 16 [1,4,15,8,14,11,10,2,0,7,6,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433949 : Forces 13 101 16 [1,4,0,8,14,11,10,2,15,7,6,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step408333 : Forces 13 101 15 [1,4,0,8,14,11,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408334 : Forces 13 101 15 [1,4,0,8,0,11,10,2,14,7,6,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357914 : Forces 13 101 14 [1,4,0,8,0,11,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step408331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408332⟩, True.intro⟩, step408333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268416 : Forces 13 101 13 [1,4,0,8,0,11,10,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357914
  decide +kernel

theorem step180482 : Forces 13 101 12 [1,4,0,8,0,11,10,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step268416
  decide +kernel

theorem step180483 : Forces 13 101 12 [1,4,0,8,0,0,10,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112839 : Forces 13 101 11 [1,4,0,8,0,0,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180480⟩, True.intro⟩, step180481⟩, step180482⟩, True.intro⟩, True.intro⟩, step180483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112840 : Forces 13 101 11 [1,4,0,8,0,0,0,2,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step60255 : Forces 13 101 10 [1,4,0,8,0,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step112835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112836⟩, True.intro⟩, step112837⟩, step112838⟩, step112839⟩, True.intro⟩, step112840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28096 : Forces 13 101 9 [1,4,0,8,0,0,0,2,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step60255
  decide +kernel

theorem step112841 : Forces 13 101 11 [1,4,0,0,8,0,0,2,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112842 : Forces 13 101 11 [1,4,10,0,8,0,0,2,0,7,6,3] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step180484 : Forces 13 101 12 [1,4,0,10,8,0,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180485 : Forces 13 101 12 [1,4,11,10,8,0,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268417 : Forces 13 101 13 [1,4,0,10,8,11,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268418 : Forces 13 101 13 [1,4,12,10,8,11,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433950 : Forces 13 101 16 [1,4,0,10,8,11,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433951 : Forces 13 101 16 [1,4,15,10,8,11,12,2,0,7,6,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step433952 : Forces 13 101 16 [1,4,0,10,8,11,12,2,15,7,6,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step408335 : Forces 13 101 15 [1,4,0,10,8,11,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357915 : Forces 13 101 14 [1,4,0,10,8,11,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step408335
  decide +kernel

theorem step268419 : Forces 13 101 13 [1,4,0,10,8,11,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357915
  decide +kernel

theorem step268420 : Forces 13 101 13 [1,4,0,10,8,11,0,2,12,7,6,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180486 : Forces 13 101 12 [1,4,0,10,8,11,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step268417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268419⟩, True.intro⟩, step268420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180487 : Forces 13 101 12 [1,4,0,10,8,0,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180488 : Forces 13 101 12 [1,4,0,10,8,0,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112843 : Forces 13 101 11 [1,4,0,10,8,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180485⟩, True.intro⟩, True.intro⟩, step180486⟩, step180487⟩, True.intro⟩, step180488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180489 : Forces 13 101 12 [1,4,0,0,8,10,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180490 : Forces 13 101 12 [1,4,11,0,8,10,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268421 : Forces 13 101 13 [1,4,0,11,8,10,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268422 : Forces 13 101 13 [1,4,12,11,8,10,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433953 : Forces 13 101 16 [1,4,0,11,8,10,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433954 : Forces 13 101 16 [1,4,15,11,8,10,12,2,0,7,6,3] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step433955 : Forces 13 101 16 [1,4,0,11,8,10,12,2,15,7,6,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step408336 : Forces 13 101 15 [1,4,0,11,8,10,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357916 : Forces 13 101 14 [1,4,0,11,8,10,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step408336
  decide +kernel

theorem step268423 : Forces 13 101 13 [1,4,0,11,8,10,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357916
  decide +kernel

theorem step268424 : Forces 13 101 13 [1,4,0,11,8,10,0,2,12,7,6,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step180491 : Forces 13 101 12 [1,4,0,11,8,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step268421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268423⟩, True.intro⟩, step268424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180492 : Forces 13 101 12 [1,4,0,0,8,10,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180493 : Forces 13 101 12 [1,4,0,0,8,10,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112844 : Forces 13 101 11 [1,4,0,0,8,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180490⟩, step180491⟩, True.intro⟩, True.intro⟩, step180492⟩, True.intro⟩, step180493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180494 : Forces 13 101 12 [1,4,0,0,8,0,10,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180495 : Forces 13 101 12 [1,4,11,0,8,0,10,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step408337 : Forces 13 101 15 [1,4,0,11,8,0,10,2,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408338 : Forces 13 101 15 [1,4,14,11,8,0,10,2,0,7,6,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step433956 : Forces 13 101 16 [1,4,0,11,8,14,10,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433957 : Forces 13 101 16 [1,4,15,11,8,14,10,2,0,7,6,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step433958 : Forces 13 101 16 [1,4,0,11,8,14,10,2,15,7,6,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step408339 : Forces 13 101 15 [1,4,0,11,8,14,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408340 : Forces 13 101 15 [1,4,0,11,8,0,10,2,14,7,6,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357917 : Forces 13 101 14 [1,4,0,11,8,0,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step408337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408338⟩, True.intro⟩, True.intro⟩, step408339⟩, True.intro⟩, True.intro⟩, step408340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268425 : Forces 13 101 13 [1,4,0,11,8,0,10,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357917
  decide +kernel

theorem step180496 : Forces 13 101 12 [1,4,0,11,8,0,10,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step268425
  decide +kernel

theorem step408341 : Forces 13 101 15 [1,4,0,0,8,11,10,2,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step408342 : Forces 13 101 15 [1,4,14,0,8,11,10,2,0,7,6,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step433959 : Forces 13 101 16 [1,4,0,14,8,11,10,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433960 : Forces 13 101 16 [1,4,15,14,8,11,10,2,0,7,6,3] [] Required := by
  refine collision 2 4 4 7 29 ?_
  decide +kernel

theorem step433961 : Forces 13 101 16 [1,4,0,14,8,11,10,2,15,7,6,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step408343 : Forces 13 101 15 [1,4,0,14,8,11,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408344 : Forces 13 101 15 [1,4,0,0,8,11,10,2,14,7,6,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357918 : Forces 13 101 14 [1,4,0,0,8,11,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step408341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408342⟩, step408343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268426 : Forces 13 101 13 [1,4,0,0,8,11,10,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357918
  decide +kernel

theorem step180497 : Forces 13 101 12 [1,4,0,0,8,11,10,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step268426
  decide +kernel

theorem step180498 : Forces 13 101 12 [1,4,0,0,8,0,10,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112845 : Forces 13 101 11 [1,4,0,0,8,0,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180495⟩, step180496⟩, True.intro⟩, step180497⟩, True.intro⟩, True.intro⟩, step180498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112846 : Forces 13 101 11 [1,4,0,0,8,0,0,2,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60256 : Forces 13 101 10 [1,4,0,0,8,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step112841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112842⟩, step112843⟩, True.intro⟩, step112844⟩, step112845⟩, True.intro⟩, step112846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28097 : Forces 13 101 9 [1,4,0,0,8,0,0,2,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step60256
  decide +kernel

theorem step112847 : Forces 13 101 11 [1,4,0,0,0,8,0,2,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step180499 : Forces 13 101 12 [1,4,10,0,0,8,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step180500 : Forces 13 101 12 [1,4,10,11,0,8,0,2,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948)] ?_
  decide +kernel

theorem step268427 : Forces 13 101 13 [1,4,10,0,11,8,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step449386 : Forces 13 101 18 [1,4,10,12,11,8,0,2,0,7,6,3] [17] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step449387 : Forces 13 101 18 [1,4,10,12,11,8,17,2,0,7,6,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step449388 : Forces 13 101 18 [1,4,10,12,11,8,0,2,17,7,6,3] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step445104 : Forces 13 101 17 [1,4,10,12,11,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step449386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449387⟩, True.intro⟩, step449388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433962 : Forces 13 101 16 [1,4,10,12,11,8,0,2,0,7,6,3] [] Required := by
  refine advance 9 12 ?_ step445104
  decide +kernel

theorem step408345 : Forces 13 101 15 [1,4,10,12,11,8,0,2,0,7,6,3] [] Required := by
  refine advance 0 3 ?_ step433962
  decide +kernel

theorem step357919 : Forces 13 101 14 [1,4,10,12,11,8,0,2,0,7,6,3] [] Required := by
  refine advance 1 3 ?_ step408345
  decide +kernel

theorem step268428 : Forces 13 101 13 [1,4,10,12,11,8,0,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357919
  decide +kernel

theorem step268429 : Forces 13 101 13 [1,4,10,0,11,8,12,2,0,7,6,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268430 : Forces 13 101 13 [1,4,10,0,11,8,0,2,12,7,6,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180501 : Forces 13 101 12 [1,4,10,0,11,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step268427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268428⟩, True.intro⟩, True.intro⟩, step268429⟩, True.intro⟩, step268430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180502 : Forces 13 101 12 [1,4,10,0,0,8,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180503 : Forces 13 101 12 [1,4,10,0,0,8,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112848 : Forces 13 101 11 [1,4,10,0,0,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180500⟩, step180501⟩, True.intro⟩, step180502⟩, True.intro⟩, step180503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180504 : Forces 13 101 12 [1,4,0,10,0,8,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180505 : Forces 13 101 12 [1,4,11,10,0,8,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268431 : Forces 13 101 13 [1,4,0,10,11,8,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268432 : Forces 13 101 13 [1,4,12,10,11,8,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433963 : Forces 13 101 16 [1,4,0,10,11,8,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433964 : Forces 13 101 16 [1,4,15,10,11,8,12,2,0,7,6,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step433965 : Forces 13 101 16 [1,4,0,10,11,8,12,2,15,7,6,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step408346 : Forces 13 101 15 [1,4,0,10,11,8,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357920 : Forces 13 101 14 [1,4,0,10,11,8,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step408346
  decide +kernel

theorem step268433 : Forces 13 101 13 [1,4,0,10,11,8,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357920
  decide +kernel

theorem step268434 : Forces 13 101 13 [1,4,0,10,11,8,0,2,12,7,6,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step180506 : Forces 13 101 12 [1,4,0,10,11,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step268431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268433⟩, True.intro⟩, step268434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180507 : Forces 13 101 12 [1,4,0,10,0,8,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180508 : Forces 13 101 12 [1,4,0,10,0,8,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112849 : Forces 13 101 11 [1,4,0,10,0,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180505⟩, True.intro⟩, step180506⟩, True.intro⟩, step180507⟩, True.intro⟩, step180508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180509 : Forces 13 101 12 [1,4,0,0,10,8,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180510 : Forces 13 101 12 [1,4,11,0,10,8,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step268435 : Forces 13 101 13 [1,4,0,11,10,8,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268436 : Forces 13 101 13 [1,4,12,11,10,8,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433966 : Forces 13 101 16 [1,4,0,11,10,8,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433967 : Forces 13 101 16 [1,4,15,11,10,8,12,2,0,7,6,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step433968 : Forces 13 101 16 [1,4,0,11,10,8,12,2,15,7,6,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step408347 : Forces 13 101 15 [1,4,0,11,10,8,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357921 : Forces 13 101 14 [1,4,0,11,10,8,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step408347
  decide +kernel

theorem step268437 : Forces 13 101 13 [1,4,0,11,10,8,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357921
  decide +kernel

theorem step268438 : Forces 13 101 13 [1,4,0,11,10,8,0,2,12,7,6,3] [] Required := by
  refine collision 3 5 7 10 21 ?_
  decide +kernel

theorem step180511 : Forces 13 101 12 [1,4,0,11,10,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step268435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268437⟩, True.intro⟩, step268438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180512 : Forces 13 101 12 [1,4,0,0,10,8,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180513 : Forces 13 101 12 [1,4,0,0,10,8,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112850 : Forces 13 101 11 [1,4,0,0,10,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180510⟩, step180511⟩, True.intro⟩, True.intro⟩, step180512⟩, True.intro⟩, step180513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180514 : Forces 13 101 12 [1,4,0,0,0,8,10,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step180515 : Forces 13 101 12 [1,4,11,0,0,8,10,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step408348 : Forces 13 101 15 [1,4,0,11,0,8,10,2,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408349 : Forces 13 101 15 [1,4,14,11,0,8,10,2,0,7,6,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step433969 : Forces 13 101 16 [1,4,0,11,14,8,10,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433970 : Forces 13 101 16 [1,4,15,11,14,8,10,2,0,7,6,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step433971 : Forces 13 101 16 [1,4,0,11,14,8,10,2,15,7,6,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step408350 : Forces 13 101 15 [1,4,0,11,14,8,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step433969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408351 : Forces 13 101 15 [1,4,0,11,0,8,10,2,14,7,6,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357922 : Forces 13 101 14 [1,4,0,11,0,8,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step408348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408349⟩, True.intro⟩, step408350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268439 : Forces 13 101 13 [1,4,0,11,0,8,10,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step357922
  decide +kernel

theorem step180516 : Forces 13 101 12 [1,4,0,11,0,8,10,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step268439
  decide +kernel

theorem step180517 : Forces 13 101 12 [1,4,0,0,11,8,10,2,0,7,6,3] [] Required := by
  refine priced 10000 [(1667,p 0xa94940b1c318818c2),(1666,p 0x992940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step180518 : Forces 13 101 12 [1,4,0,0,0,8,10,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112851 : Forces 13 101 11 [1,4,0,0,0,8,10,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step180514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180515⟩, step180516⟩, step180517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112852 : Forces 13 101 11 [1,4,0,0,0,8,0,2,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60257 : Forces 13 101 10 [1,4,0,0,0,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step112847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112848⟩, step112849⟩, step112850⟩, True.intro⟩, step112851⟩, True.intro⟩, step112852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28098 : Forces 13 101 9 [1,4,0,0,0,8,0,2,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step60257
  decide +kernel

theorem step28099 : Forces 13 101 9 [1,4,0,0,0,0,8,2,0,7,6,3] [] Required := by
  refine priced 25 [(1,p 0x19312818939344d2c518828c2),(1,p 0x19312816939344d2c418820c2),(9,p 0x1a59218c6)] ?_
  decide +kernel

theorem step28100 : Forces 13 101 9 [1,4,0,0,0,0,0,2,8,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step12799 : Forces 13 101 8 [1,4,0,0,0,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step28094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28095⟩, step28096⟩, step28097⟩, step28098⟩, step28099⟩, True.intro⟩, step28100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
