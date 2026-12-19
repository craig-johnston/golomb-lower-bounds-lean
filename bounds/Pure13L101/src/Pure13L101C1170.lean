import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7450 : Forces 13 101 7 [1,0,5,0,3,0,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step36227 : Forces 13 101 9 [1,6,5,0,3,0,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step36228 : Forces 13 101 9 [1,6,5,8,3,0,0,0,4,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step36229 : Forces 13 101 9 [1,6,5,0,3,8,0,0,4,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step76690 : Forces 13 101 10 [1,6,5,0,3,0,8,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76691 : Forces 13 101 10 [1,6,5,9,3,0,8,0,4,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76692 : Forces 13 101 10 [1,6,5,0,3,9,8,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step76693 : Forces 13 101 10 [1,6,5,0,3,0,8,9,4,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step76694 : Forces 13 101 10 [1,6,5,0,3,0,8,0,4,9,0,2] [] Required := by
  refine priced 5001 [(96,p 0x3262d4316932520e4c931468c41852082902),(385,p 0x3262d431692a520e44731468a41852082902),(96,p 0x3262d431692a4a0e3c731458a41842082102),(673,p 0x62d621081a318a)] ?_
  decide +kernel

theorem step76695 : Forces 13 101 10 [1,6,5,0,3,0,8,0,4,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36230 : Forces 13 101 9 [1,6,5,0,3,0,8,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76691⟩, True.intro⟩, step76692⟩, True.intro⟩, step76693⟩, True.intro⟩, step76694⟩, step76695⟩, True.intro⟩
  decide +kernel

theorem step36231 : Forces 13 101 9 [1,6,5,0,3,0,0,8,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step36232 : Forces 13 101 9 [1,6,5,0,3,0,0,0,4,8,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step76696 : Forces 13 101 10 [1,6,5,0,3,0,0,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step76697 : Forces 13 101 10 [1,6,5,9,3,0,0,0,4,0,8,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step76698 : Forces 13 101 10 [1,6,5,0,3,9,0,0,4,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step378991 : Forces 13 101 14 [1,6,5,0,3,0,9,0,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step378992 : Forces 13 101 14 [1,6,5,13,3,0,9,0,4,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step419405 : Forces 13 101 15 [1,6,5,0,3,13,9,0,4,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step419406 : Forces 13 101 15 [1,6,5,14,3,13,9,0,4,0,8,2] [] Required := by
  refine collision 2 5 5 7 22 ?_
  decide +kernel

theorem step439023 : Forces 13 101 16 [1,6,5,0,3,13,9,14,4,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439024 : Forces 13 101 16 [1,6,5,15,3,13,9,14,4,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step439025 : Forces 13 101 16 [1,6,5,0,3,13,9,14,4,15,8,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step419407 : Forces 13 101 15 [1,6,5,0,3,13,9,14,4,0,8,2] [] Required := by
  refine splitGap ?_ step439023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419408 : Forces 13 101 15 [1,6,5,0,3,13,9,0,4,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step378993 : Forces 13 101 14 [1,6,5,0,3,13,9,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step419405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419407⟩, True.intro⟩, step419408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419409 : Forces 13 101 15 [1,6,5,0,3,0,9,13,4,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419410 : Forces 13 101 15 [1,6,5,14,3,0,9,13,4,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419411 : Forces 13 101 15 [1,6,5,0,3,14,9,13,4,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step419412 : Forces 13 101 15 [1,6,5,0,3,0,9,13,4,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step378994 : Forces 13 101 14 [1,6,5,0,3,0,9,13,4,0,8,2] [] Required := by
  refine splitGap ?_ step419409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419410⟩, True.intro⟩, step419411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419413 : Forces 13 101 15 [1,6,5,0,3,0,9,0,4,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step419414 : Forces 13 101 15 [1,6,5,14,3,0,9,0,4,13,8,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step419415 : Forces 13 101 15 [1,6,5,0,3,14,9,0,4,13,8,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step419416 : Forces 13 101 15 [1,6,5,0,3,0,9,14,4,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step378995 : Forces 13 101 14 [1,6,5,0,3,0,9,0,4,13,8,2] [] Required := by
  refine splitGap ?_ step419413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419414⟩, True.intro⟩, step419415⟩, True.intro⟩, step419416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306225 : Forces 13 101 13 [1,6,5,0,3,0,9,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step378991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378992⟩, True.intro⟩, step378993⟩, True.intro⟩, step378994⟩, True.intro⟩, step378995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213539 : Forces 13 101 12 [1,6,5,0,3,0,9,0,4,0,8,2] [] Required := by
  refine advance 0 3 ?_ step306225
  decide +kernel

theorem step136826 : Forces 13 101 11 [1,6,5,0,3,0,9,0,4,0,8,2] [] Required := by
  refine advance 1 3 ?_ step213539
  decide +kernel

theorem step76699 : Forces 13 101 10 [1,6,5,0,3,0,9,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136826
  decide +kernel

theorem step76700 : Forces 13 101 10 [1,6,5,0,3,0,0,9,4,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step76701 : Forces 13 101 10 [1,6,5,0,3,0,0,0,4,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x44f3463142908),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step36233 : Forces 13 101 9 [1,6,5,0,3,0,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step76696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76697⟩, True.intro⟩, step76698⟩, step76699⟩, step76700⟩, True.intro⟩, step76701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16218 : Forces 13 101 8 [1,6,5,0,3,0,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step36227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36228⟩, True.intro⟩, step36229⟩, step36230⟩, step36231⟩, True.intro⟩, step36232⟩, step36233⟩, True.intro⟩
  decide +kernel

theorem step7451 : Forces 13 101 7 [1,6,5,0,3,0,0,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16218
  decide +kernel

theorem step7452 : Forces 13 101 7 [1,0,5,6,3,0,0,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step16219 : Forces 13 101 8 [1,0,5,0,3,6,0,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step16220 : Forces 13 101 8 [1,7,5,0,3,6,0,0,4,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478e41862083102),(1429,p 0x65529492239ce)] ?_
  decide +kernel

theorem step16221 : Forces 13 101 8 [1,0,5,7,3,6,0,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step16222 : Forces 13 101 8 [1,0,5,0,3,6,7,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16223 : Forces 13 101 8 [1,0,5,0,3,6,0,7,4,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16224 : Forces 13 101 8 [1,0,5,0,3,6,0,0,4,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16225 : Forces 13 101 8 [1,0,5,0,3,6,0,0,4,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7453 : Forces 13 101 7 [1,0,5,0,3,6,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step16219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16220⟩, True.intro⟩, step16221⟩, True.intro⟩, True.intro⟩, step16222⟩, step16223⟩, True.intro⟩, step16224⟩, step16225⟩, True.intro⟩
  decide +kernel

theorem step16226 : Forces 13 101 8 [1,0,5,0,3,0,6,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step76702 : Forces 13 101 10 [1,7,5,0,3,0,6,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step76703 : Forces 13 101 10 [1,7,5,9,3,0,6,0,4,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step76704 : Forces 13 101 10 [1,7,5,0,3,9,6,0,4,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step76705 : Forces 13 101 10 [1,7,5,0,3,0,6,9,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step76706 : Forces 13 101 10 [1,7,5,0,3,0,6,0,4,9,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step136827 : Forces 13 101 11 [1,7,5,0,3,0,6,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step136828 : Forces 13 101 11 [1,7,5,10,3,0,6,0,4,0,9,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136829 : Forces 13 101 11 [1,7,5,0,3,10,6,0,4,0,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step136830 : Forces 13 101 11 [1,7,5,0,3,0,6,10,4,0,9,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step136831 : Forces 13 101 11 [1,7,5,0,3,0,6,0,4,10,9,2] [] Required := by
  refine priced 10000 [(222,p 0x2a4a0e3c731468a41852082902),(1778,p 0xa92838f1cc5162906),(889,p 0x3463142108)] ?_
  decide +kernel

theorem step76707 : Forces 13 101 10 [1,7,5,0,3,0,6,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step136827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136828⟩, True.intro⟩, step136829⟩, True.intro⟩, step136830⟩, True.intro⟩, step136831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36234 : Forces 13 101 9 [1,7,5,0,3,0,6,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step76702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76703⟩, True.intro⟩, step76704⟩, True.intro⟩, step76705⟩, True.intro⟩, step76706⟩, step76707⟩, True.intro⟩
  decide +kernel

theorem step16227 : Forces 13 101 8 [1,7,5,0,3,0,6,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step36234
  decide +kernel

theorem step16228 : Forces 13 101 8 [1,0,5,7,3,0,6,0,4,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step16229 : Forces 13 101 8 [1,0,5,0,3,7,6,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16230 : Forces 13 101 8 [1,0,5,0,3,0,6,7,4,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step16231 : Forces 13 101 8 [1,0,5,0,3,0,6,0,4,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step36235 : Forces 13 101 9 [1,0,5,0,3,0,6,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step36236 : Forces 13 101 9 [1,8,5,0,3,0,6,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36237 : Forces 13 101 9 [1,0,5,8,3,0,6,0,4,0,7,2] [] Required := by
  refine priced 10004 [(385,p 0x19314932620e4c831441881cc3162882),(192,p 0xc98a495250722398a1cc4162882),(577,p 0xc98a495250722398a1cc4122082),(961,p 0xa1082)] ?_
  decide +kernel

theorem step36238 : Forces 13 101 9 [1,0,5,0,3,8,6,0,4,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492e520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step36239 : Forces 13 101 9 [1,0,5,0,3,0,6,8,4,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step36240 : Forces 13 101 9 [1,0,5,0,3,0,6,0,4,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step16232 : Forces 13 101 8 [1,0,5,0,3,0,6,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step36235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36236⟩, True.intro⟩, step36237⟩, True.intro⟩, step36238⟩, True.intro⟩, step36239⟩, True.intro⟩, step36240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7454 : Forces 13 101 7 [1,0,5,0,3,0,6,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step16226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16227⟩, True.intro⟩, step16228⟩, True.intro⟩, step16229⟩, True.intro⟩, step16230⟩, True.intro⟩, step16231⟩, step16232⟩, True.intro⟩
  decide +kernel

theorem step7455 : Forces 13 101 7 [1,0,5,0,3,0,0,6,4,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step7456 : Forces 13 101 7 [1,0,5,0,3,0,0,0,4,6,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step16233 : Forces 13 101 8 [1,0,5,0,3,0,0,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step16234 : Forces 13 101 8 [1,7,5,0,3,0,0,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16235 : Forces 13 101 8 [1,0,5,7,3,0,0,0,4,0,6,2] [] Required := by
  refine priced 9998 [(595,p 0x3262926554c8314398818c3162882),(357,p 0x193149329a2398a1cc4162882),(119,p 0x1931492a99e398a1cc4122082),(834,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step76708 : Forces 13 101 10 [1,0,5,0,3,7,0,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step76709 : Forces 13 101 10 [1,9,5,0,3,7,0,0,4,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step76710 : Forces 13 101 10 [1,0,5,9,3,7,0,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step76711 : Forces 13 101 10 [1,0,5,0,3,7,9,0,4,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e250612828f1c83162882),(1,p 0x64c524992838b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step76712 : Forces 13 101 10 [1,0,5,0,3,7,0,9,4,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step76713 : Forces 13 101 10 [1,0,5,0,3,7,0,0,4,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step36241 : Forces 13 101 9 [1,0,5,0,3,7,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step76708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76709⟩, True.intro⟩, step76710⟩, True.intro⟩, True.intro⟩, step76711⟩, step76712⟩, True.intro⟩, step76713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16236 : Forces 13 101 8 [1,0,5,0,3,7,0,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36241
  decide +kernel

theorem step76714 : Forces 13 101 10 [1,0,5,0,3,0,7,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213540 : Forces 13 101 12 [1,9,5,0,3,0,7,0,4,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213541 : Forces 13 101 12 [1,9,5,11,3,0,7,0,4,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213542 : Forces 13 101 12 [1,9,5,0,3,11,7,0,4,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step213543 : Forces 13 101 12 [1,9,5,0,3,0,7,11,4,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step213544 : Forces 13 101 12 [1,9,5,0,3,0,7,0,4,11,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136832 : Forces 13 101 11 [1,9,5,0,3,0,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step213540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213541⟩, True.intro⟩, step213542⟩, True.intro⟩, step213543⟩, True.intro⟩, step213544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76715 : Forces 13 101 10 [1,9,5,0,3,0,7,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136832
  decide +kernel

theorem step76716 : Forces 13 101 10 [1,0,5,9,3,0,7,0,4,0,6,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step136833 : Forces 13 101 11 [1,0,5,0,3,9,7,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136834 : Forces 13 101 11 [1,10,5,0,3,9,7,0,4,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step136835 : Forces 13 101 11 [1,0,5,10,3,9,7,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step136836 : Forces 13 101 11 [1,0,5,0,3,9,7,10,4,0,6,2] [] Required := by
  refine priced 10000 [(119,p 0x326292314814a3911c831a3082),(357,p 0x326292314814a38f1c83162882),(1310,p 0xc94a48b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step136837 : Forces 13 101 11 [1,0,5,0,3,9,7,0,4,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step76717 : Forces 13 101 10 [1,0,5,0,3,9,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step136833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136834⟩, True.intro⟩, step136835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136836⟩, True.intro⟩, step136837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76718 : Forces 13 101 10 [1,0,5,0,3,0,7,9,4,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76719 : Forces 13 101 10 [1,0,5,0,3,0,7,0,4,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36242 : Forces 13 101 9 [1,0,5,0,3,0,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step76714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76715⟩, True.intro⟩, step76716⟩, True.intro⟩, step76717⟩, True.intro⟩, step76718⟩, True.intro⟩, step76719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16237 : Forces 13 101 8 [1,0,5,0,3,0,7,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36242
  decide +kernel

theorem step16238 : Forces 13 101 8 [1,0,5,0,3,0,0,7,4,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482e992628d1883162882),(392,p 0x326292314826990628d1883162882),(196,p 0x79a318a10840e1882),(197,p 0xf18c60e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step16239 : Forces 13 101 8 [1,0,5,0,3,0,0,0,4,7,6,2] [] Required := by
  refine priced 9999 [(333,p 0xba678e628d1883122082),(334,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(333,p 0x9a278e628b14830e1882),(167,p 0x2689e318a14840e1882),(333,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step7457 : Forces 13 101 7 [1,0,5,0,3,0,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step16233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16234⟩, True.intro⟩, step16235⟩, True.intro⟩, step16236⟩, step16237⟩, step16238⟩, True.intro⟩, step16239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2954 : Forces 13 101 6 [1,0,5,0,3,0,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7451⟩, True.intro⟩, step7452⟩, True.intro⟩, step7453⟩, step7454⟩, step7455⟩, True.intro⟩, step7456⟩, step7457⟩, True.intro⟩
  decide +kernel

theorem step2955 : Forces 13 101 6 [1,0,0,5,3,0,0,0,4,0,0,2] [] Required := by
  refine priced 73 [(1,p 0x1964c524caa99262883106962882),(5,p 0x1964c524ca699062873105962882),(2,p 0x1964c524aa678e62873105962882),(4,p 0xc94a50f18c60a1082)] ?_
  decide +kernel

theorem step7458 : Forces 13 101 7 [1,0,0,0,3,5,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc20e51e5962882),(1,p 0x1964c5249a641cc1ce51a4922082),(1,p 0x3262944d11ce61638e1882)] ?_
  decide +kernel

theorem step7459 : Forces 13 101 7 [1,6,0,0,3,5,0,0,4,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0xcb2629265528e612728f34618830c2),(357,p 0xcb25a924cf1ce60e728b1c318818c2),(358,p 0xc94a50739c18c6),(1785,p 0x5ad6)] ?_
  decide +kernel

theorem step7460 : Forces 13 101 7 [1,0,6,0,3,5,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step7461 : Forces 13 101 7 [1,0,0,6,3,5,0,0,4,0,0,2] [] Required := by
  refine priced 9997 [(21,p 0xcb2629265728e612728939079e3882),(928,p 0xcb2629265324e61072873905962882),(190,p 0xcb262924cf1ce60e72873905922082),(253,p 0xc94a50f1ce60a1082)] ?_
  decide +kernel

theorem step7462 : Forces 13 101 7 [1,0,0,0,3,5,6,0,4,0,0,2] [] Required := by
  refine priced 10001 [(216,p 0xcb2629264c41c620c31052679e3882),(431,p 0xcb2629254941c4a0c25051e6962882),(456,p 0x32c98a49321071a38e1882),(360,p 0x64a52838e1882)] ?_
  decide +kernel

theorem step7463 : Forces 13 101 7 [1,0,0,0,3,5,0,6,4,0,0,2] [] Required := by
  refine priced 5000 [(357,p 0xcb2629231482a49cc24e51a69a3082),(143,p 0xcb2629231482a49cc24e51a58e1882)] ?_
  decide +kernel

theorem step7464 : Forces 13 101 7 [1,0,0,0,3,5,0,0,4,6,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7465 : Forces 13 101 7 [1,0,0,0,3,5,0,0,4,0,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step2956 : Forces 13 101 6 [1,0,0,0,3,5,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7459⟩, step7460⟩, step7461⟩, True.intro⟩, True.intro⟩, step7462⟩, step7463⟩, True.intro⟩, step7464⟩, step7465⟩, True.intro⟩
  decide +kernel

end Pure13L101
