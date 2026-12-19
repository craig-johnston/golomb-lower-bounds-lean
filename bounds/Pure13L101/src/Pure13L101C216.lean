import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4461 : Forces 13 101 7 [1,0,2,0,4,0,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step4462 : Forces 13 101 7 [1,6,2,0,4,0,0,0,0,0,5,3] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step4463 : Forces 13 101 7 [1,0,2,6,4,0,0,0,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step11156 : Forces 13 101 8 [1,0,2,0,4,6,0,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step11157 : Forces 13 101 8 [1,7,2,0,4,6,0,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11158 : Forces 13 101 8 [1,0,2,7,4,6,0,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step11159 : Forces 13 101 8 [1,0,2,0,4,6,7,0,0,0,5,3] [] Required := by
  refine priced 10002 [(129,p 0x32cb2620e310618829120831e3882),(355,p 0x32cae520e250612828f1c831a3082),(677,p 0x195d3210710830b14830e1882),(549,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step55227 : Forces 13 101 10 [1,0,2,0,4,6,0,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55228 : Forces 13 101 10 [1,9,2,0,4,6,0,7,0,0,5,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step55229 : Forces 13 101 10 [1,0,2,9,4,6,0,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step55230 : Forces 13 101 10 [1,0,2,0,4,6,9,7,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55231 : Forces 13 101 10 [1,0,2,0,4,6,0,7,9,0,5,3] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55232 : Forces 13 101 10 [1,0,2,0,4,6,0,7,0,9,5,3] [] Required := by
  refine priced 20 [(2,p 0xc96941320e610728d1883122082),(1,p 0xa92941120e60e728b14830e1882),(1,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step24881 : Forces 13 101 9 [1,0,2,0,4,6,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step55227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55228⟩, True.intro⟩, step55229⟩, True.intro⟩, True.intro⟩, step55230⟩, True.intro⟩, step55231⟩, step55232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11160 : Forces 13 101 8 [1,0,2,0,4,6,0,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24881
  decide +kernel

theorem step11161 : Forces 13 101 8 [1,0,2,0,4,6,0,0,7,0,5,3] [] Required := by
  refine priced 999999 [(42553,p 0x32629265524e612728f1c831a3082),(26596,p 0x32629265324e612728d1883162882),(31915,p 0x3262924d11ce60e728b10830e1882),(21276,p 0x325a924d11ce60e728910830e1882),(37234,p 0x14a5111ce70e1882)] ?_
  decide +kernel

theorem step11162 : Forces 13 101 8 [1,0,2,0,4,6,0,0,0,7,5,3] [] Required := by
  refine priced 10000 [(568,p 0x1965320e610728d1883162882),(227,p 0x1955120e610728d14830e1882),(796,p 0x174d120e60e728b14830e1882),(341,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step4464 : Forces 13 101 7 [1,0,2,0,4,6,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step11156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11157⟩, True.intro⟩, step11158⟩, True.intro⟩, True.intro⟩, step11159⟩, step11160⟩, step11161⟩, step11162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11163 : Forces 13 101 8 [1,0,2,0,4,0,6,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step11164 : Forces 13 101 8 [1,7,2,0,4,0,6,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11165 : Forces 13 101 8 [1,0,2,7,4,0,6,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step11166 : Forces 13 101 8 [1,0,2,0,4,7,6,0,0,0,5,3] [] Required := by
  refine priced 10002 [(129,p 0x32cb2620e310618829120831e3882),(355,p 0x32cae520e250612828f1c831a3082),(677,p 0x195d3210710830b14830e1882),(549,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step55233 : Forces 13 101 10 [1,0,2,0,4,0,6,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step405794 : Forces 13 101 15 [1,9,2,0,4,0,6,7,0,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step405795 : Forces 13 101 15 [1,9,2,14,4,0,6,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step405796 : Forces 13 101 15 [1,9,2,0,4,14,6,7,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step432868 : Forces 13 101 16 [1,9,2,0,4,0,6,7,14,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432869 : Forces 13 101 16 [1,9,2,15,4,0,6,7,14,0,5,3] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step432870 : Forces 13 101 16 [1,9,2,0,4,15,6,7,14,0,5,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step444704 : Forces 13 101 17 [1,9,2,0,4,0,6,7,14,15,5,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444705 : Forces 13 101 17 [1,9,2,16,4,0,6,7,14,15,5,3] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step444706 : Forces 13 101 17 [1,9,2,0,4,16,6,7,14,15,5,3] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step432871 : Forces 13 101 16 [1,9,2,0,4,0,6,7,14,15,5,3] [] Required := by
  refine splitGap ?_ step444704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444705⟩, True.intro⟩, step444706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405797 : Forces 13 101 15 [1,9,2,0,4,0,6,7,14,0,5,3] [] Required := by
  refine splitGap ?_ step432868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432869⟩, True.intro⟩, step432870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432872 : Forces 13 101 16 [1,9,2,0,4,0,6,7,0,14,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step432873 : Forces 13 101 16 [1,9,2,15,4,0,6,7,0,14,5,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step432874 : Forces 13 101 16 [1,9,2,0,4,15,6,7,0,14,5,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step432875 : Forces 13 101 16 [1,9,2,0,4,0,6,7,15,14,5,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step405798 : Forces 13 101 15 [1,9,2,0,4,0,6,7,0,14,5,3] [] Required := by
  refine splitGap ?_ step432872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432873⟩, True.intro⟩, step432874⟩, True.intro⟩, True.intro⟩, step432875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352918 : Forces 13 101 14 [1,9,2,0,4,0,6,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step405794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405795⟩, True.intro⟩, step405796⟩, True.intro⟩, True.intro⟩, step405797⟩, step405798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261925 : Forces 13 101 13 [1,9,2,0,4,0,6,7,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step352918
  decide +kernel

theorem step173657 : Forces 13 101 12 [1,9,2,0,4,0,6,7,0,0,5,3] [] Required := by
  refine advance 0 3 ?_ step261925
  decide +kernel

theorem step107129 : Forces 13 101 11 [1,9,2,0,4,0,6,7,0,0,5,3] [] Required := by
  refine advance 1 3 ?_ step173657
  decide +kernel

theorem step55234 : Forces 13 101 10 [1,9,2,0,4,0,6,7,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step107129
  decide +kernel

theorem step55235 : Forces 13 101 10 [1,0,2,9,4,0,6,7,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step55236 : Forces 13 101 10 [1,0,2,0,4,9,6,7,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step55237 : Forces 13 101 10 [1,0,2,0,4,0,6,7,9,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step107130 : Forces 13 101 11 [1,0,2,0,4,0,6,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107131 : Forces 13 101 11 [1,10,2,0,4,0,6,7,0,9,5,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step107132 : Forces 13 101 11 [1,0,2,10,4,0,6,7,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step107133 : Forces 13 101 11 [1,0,2,0,4,10,6,7,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step107134 : Forces 13 101 11 [1,0,2,0,4,0,6,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step55238 : Forces 13 101 10 [1,0,2,0,4,0,6,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step107130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107131⟩, True.intro⟩, step107132⟩, True.intro⟩, step107133⟩, True.intro⟩, True.intro⟩, step107134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24882 : Forces 13 101 9 [1,0,2,0,4,0,6,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step55233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55234⟩, True.intro⟩, step55235⟩, True.intro⟩, step55236⟩, True.intro⟩, True.intro⟩, step55237⟩, step55238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11167 : Forces 13 101 8 [1,0,2,0,4,0,6,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24882
  decide +kernel

theorem step55239 : Forces 13 101 10 [1,0,2,0,4,0,6,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step352919 : Forces 13 101 14 [1,9,2,0,4,0,6,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step352920 : Forces 13 101 14 [1,9,2,13,4,0,6,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step405799 : Forces 13 101 15 [1,9,2,0,4,13,6,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405800 : Forces 13 101 15 [1,9,2,14,4,13,6,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step432876 : Forces 13 101 16 [1,9,2,0,4,13,6,14,7,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432877 : Forces 13 101 16 [1,9,2,15,4,13,6,14,7,0,5,3] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step432878 : Forces 13 101 16 [1,9,2,0,4,13,6,14,7,15,5,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step405801 : Forces 13 101 15 [1,9,2,0,4,13,6,14,7,0,5,3] [] Required := by
  refine splitGap ?_ step432876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405802 : Forces 13 101 15 [1,9,2,0,4,13,6,0,7,14,5,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step352921 : Forces 13 101 14 [1,9,2,0,4,13,6,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step405799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405801⟩, True.intro⟩, step405802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405803 : Forces 13 101 15 [1,9,2,0,4,0,6,13,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405804 : Forces 13 101 15 [1,9,2,14,4,0,6,13,7,0,5,3] [] Required := by
  refine collision 2 5 7 9 20 ?_
  decide +kernel

theorem step405805 : Forces 13 101 15 [1,9,2,0,4,14,6,13,7,0,5,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step405806 : Forces 13 101 15 [1,9,2,0,4,0,6,13,7,14,5,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step352922 : Forces 13 101 14 [1,9,2,0,4,0,6,13,7,0,5,3] [] Required := by
  refine splitGap ?_ step405803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405804⟩, True.intro⟩, step405805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352923 : Forces 13 101 14 [1,9,2,0,4,0,6,0,7,13,5,3] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step261926 : Forces 13 101 13 [1,9,2,0,4,0,6,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step352919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352920⟩, True.intro⟩, step352921⟩, True.intro⟩, step352922⟩, True.intro⟩, step352923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173658 : Forces 13 101 12 [1,9,2,0,4,0,6,0,7,0,5,3] [] Required := by
  refine advance 0 3 ?_ step261926
  decide +kernel

theorem step107135 : Forces 13 101 11 [1,9,2,0,4,0,6,0,7,0,5,3] [] Required := by
  refine advance 1 3 ?_ step173658
  decide +kernel

theorem step55240 : Forces 13 101 10 [1,9,2,0,4,0,6,0,7,0,5,3] [] Required := by
  refine advance 0 2 ?_ step107135
  decide +kernel

theorem step55241 : Forces 13 101 10 [1,0,2,9,4,0,6,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107136 : Forces 13 101 11 [1,0,2,0,4,9,6,0,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107137 : Forces 13 101 11 [1,10,2,0,4,9,6,0,7,0,5,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107138 : Forces 13 101 11 [1,0,2,10,4,9,6,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107139 : Forces 13 101 11 [1,0,2,0,4,9,6,10,7,0,5,3] [] Required := by
  refine priced 10002 [(411,p 0x326292314814a38d1883162882),(222,p 0x19314918a40d1883162882),(126,p 0x19314916a40d1483162882),(159,p 0x192d4914a40b1483162882),(633,p 0x18a50910830e1882),(31,p 0x294a0e1882)] ?_
  decide +kernel

theorem step107140 : Forces 13 101 11 [1,0,2,0,4,9,6,0,7,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55242 : Forces 13 101 10 [1,0,2,0,4,9,6,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step107136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107137⟩, True.intro⟩, step107138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107139⟩, True.intro⟩, step107140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55243 : Forces 13 101 10 [1,0,2,0,4,0,6,9,7,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55244 : Forces 13 101 10 [1,0,2,0,4,0,6,0,7,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24883 : Forces 13 101 9 [1,0,2,0,4,0,6,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step55239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55240⟩, True.intro⟩, step55241⟩, True.intro⟩, step55242⟩, True.intro⟩, step55243⟩, True.intro⟩, step55244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11168 : Forces 13 101 8 [1,0,2,0,4,0,6,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24883
  decide +kernel

theorem step11169 : Forces 13 101 8 [1,0,2,0,4,0,6,0,0,7,5,3] [] Required := by
  refine priced 80 [(2,p 0x1964b41c890628d1883162882),(3,p 0x1954941c88e628b14830e1882),(12,p 0x154c841c78e628b14830e1882),(1,p 0x9a2420e18c60e1882)] ?_
  decide +kernel

theorem step4465 : Forces 13 101 7 [1,0,2,0,4,0,6,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step11163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11164⟩, True.intro⟩, step11165⟩, True.intro⟩, step11166⟩, True.intro⟩, step11167⟩, step11168⟩, step11169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11170 : Forces 13 101 8 [1,0,2,0,4,0,0,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step11171 : Forces 13 101 8 [1,7,2,0,4,0,0,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11172 : Forces 13 101 8 [1,0,2,7,4,0,0,6,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step55245 : Forces 13 101 10 [1,0,2,0,4,7,0,6,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step55246 : Forces 13 101 10 [1,9,2,0,4,7,0,6,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55247 : Forces 13 101 10 [1,0,2,9,4,7,0,6,0,0,5,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55248 : Forces 13 101 10 [1,0,2,0,4,7,9,6,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612928f1c83162882),(1,p 0x653252812938b14830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step55249 : Forces 13 101 10 [1,0,2,0,4,7,0,6,9,0,5,3] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step107141 : Forces 13 101 11 [1,0,2,0,4,7,0,6,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step107142 : Forces 13 101 11 [1,10,2,0,4,7,0,6,0,9,5,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step107143 : Forces 13 101 11 [1,0,2,10,4,7,0,6,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step107144 : Forces 13 101 11 [1,0,2,0,4,7,10,6,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step107145 : Forces 13 101 11 [1,0,2,0,4,7,0,6,10,9,5,3] [] Required := by
  refine priced 10002 [(411,p 0x1524e610728d1883162882),(222,p 0x1324e610728d1883162882),(126,p 0x1320e610728d1483162882),(159,p 0x1320e610728b1483162882),(601,p 0x890730910830e1882),(32,p 0x10738910830e1882),(31,p 0x20e70e1882)] ?_
  decide +kernel

theorem step55250 : Forces 13 101 10 [1,0,2,0,4,7,0,6,0,9,5,3] [] Required := by
  refine splitGap ?_ step107141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107142⟩, True.intro⟩, step107143⟩, True.intro⟩, True.intro⟩, step107144⟩, True.intro⟩, step107145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24884 : Forces 13 101 9 [1,0,2,0,4,7,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step55245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55246⟩, True.intro⟩, step55247⟩, True.intro⟩, True.intro⟩, step55248⟩, True.intro⟩, step55249⟩, step55250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11173 : Forces 13 101 8 [1,0,2,0,4,7,0,6,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24884
  decide +kernel

theorem step55251 : Forces 13 101 10 [1,0,2,0,4,0,7,6,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step405807 : Forces 13 101 15 [1,9,2,0,4,0,7,6,0,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step405808 : Forces 13 101 15 [1,9,2,14,4,0,7,6,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step405809 : Forces 13 101 15 [1,9,2,0,4,14,7,6,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step432879 : Forces 13 101 16 [1,9,2,0,4,0,7,6,14,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432880 : Forces 13 101 16 [1,9,2,15,4,0,7,6,14,0,5,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step444707 : Forces 13 101 17 [1,9,2,0,4,15,7,6,14,0,5,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444708 : Forces 13 101 17 [1,9,2,16,4,15,7,6,14,0,5,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step449314 : Forces 13 101 18 [1,9,2,0,4,15,7,6,14,16,5,3] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449315 : Forces 13 101 18 [1,9,2,17,4,15,7,6,14,16,5,3] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step444709 : Forces 13 101 17 [1,9,2,0,4,15,7,6,14,16,5,3] [] Required := by
  refine splitGap ?_ step449314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432881 : Forces 13 101 16 [1,9,2,0,4,15,7,6,14,0,5,3] [] Required := by
  refine splitGap ?_ step444707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432882 : Forces 13 101 16 [1,9,2,0,4,0,7,6,14,15,5,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step405810 : Forces 13 101 15 [1,9,2,0,4,0,7,6,14,0,5,3] [] Required := by
  refine splitGap ?_ step432879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432880⟩, True.intro⟩, step432881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432883 : Forces 13 101 16 [1,9,2,0,4,0,7,6,0,14,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step432884 : Forces 13 101 16 [1,9,2,15,4,0,7,6,0,14,5,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step432885 : Forces 13 101 16 [1,9,2,0,4,15,7,6,0,14,5,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step444710 : Forces 13 101 17 [1,9,2,0,4,0,7,6,15,14,5,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444711 : Forces 13 101 17 [1,9,2,16,4,0,7,6,15,14,5,3] [] Required := by
  refine collision 2 5 9 12 22 ?_
  decide +kernel

theorem step444712 : Forces 13 101 17 [1,9,2,0,4,16,7,6,15,14,5,3] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step432886 : Forces 13 101 16 [1,9,2,0,4,0,7,6,15,14,5,3] [] Required := by
  refine splitGap ?_ step444710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444711⟩, True.intro⟩, step444712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405811 : Forces 13 101 15 [1,9,2,0,4,0,7,6,0,14,5,3] [] Required := by
  refine splitGap ?_ step432883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432884⟩, True.intro⟩, step432885⟩, True.intro⟩, True.intro⟩, step432886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352924 : Forces 13 101 14 [1,9,2,0,4,0,7,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step405807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405808⟩, True.intro⟩, step405809⟩, True.intro⟩, True.intro⟩, step405810⟩, step405811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261927 : Forces 13 101 13 [1,9,2,0,4,0,7,6,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step352924
  decide +kernel

theorem step173659 : Forces 13 101 12 [1,9,2,0,4,0,7,6,0,0,5,3] [] Required := by
  refine advance 0 3 ?_ step261927
  decide +kernel

theorem step107146 : Forces 13 101 11 [1,9,2,0,4,0,7,6,0,0,5,3] [] Required := by
  refine advance 1 3 ?_ step173659
  decide +kernel

theorem step55252 : Forces 13 101 10 [1,9,2,0,4,0,7,6,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step107146
  decide +kernel

theorem step55253 : Forces 13 101 10 [1,0,2,9,4,0,7,6,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step55254 : Forces 13 101 10 [1,0,2,0,4,9,7,6,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step55255 : Forces 13 101 10 [1,0,2,0,4,0,7,6,9,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step107147 : Forces 13 101 11 [1,0,2,0,4,0,7,6,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step107148 : Forces 13 101 11 [1,10,2,0,4,0,7,6,0,9,5,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step107149 : Forces 13 101 11 [1,0,2,10,4,0,7,6,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step107150 : Forces 13 101 11 [1,0,2,0,4,10,7,6,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step107151 : Forces 13 101 11 [1,0,2,0,4,0,7,6,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step55256 : Forces 13 101 10 [1,0,2,0,4,0,7,6,0,9,5,3] [] Required := by
  refine splitGap ?_ step107147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107148⟩, True.intro⟩, step107149⟩, True.intro⟩, step107150⟩, True.intro⟩, True.intro⟩, step107151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24885 : Forces 13 101 9 [1,0,2,0,4,0,7,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step55251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55252⟩, True.intro⟩, step55253⟩, True.intro⟩, step55254⟩, True.intro⟩, True.intro⟩, step55255⟩, step55256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11174 : Forces 13 101 8 [1,0,2,0,4,0,7,6,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24885
  decide +kernel

theorem step11175 : Forces 13 101 8 [1,0,2,0,4,0,0,6,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11176 : Forces 13 101 8 [1,0,2,0,4,0,0,6,0,7,5,3] [] Required := by
  refine priced 10001 [(686,p 0x1931282a890628d1883162882),(98,p 0x1931282a890628d1883122082),(589,p 0x1525282288e628b14830e1882),(392,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step4466 : Forces 13 101 7 [1,0,2,0,4,0,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step11170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11171⟩, True.intro⟩, step11172⟩, True.intro⟩, step11173⟩, step11174⟩, True.intro⟩, step11175⟩, step11176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11177 : Forces 13 101 8 [1,0,2,0,4,0,0,0,6,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step11178 : Forces 13 101 8 [1,7,2,0,4,0,0,0,6,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11179 : Forces 13 101 8 [1,0,2,7,4,0,0,0,6,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step55257 : Forces 13 101 10 [1,0,2,0,4,7,0,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55258 : Forces 13 101 10 [1,9,2,0,4,7,0,0,6,0,5,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step55259 : Forces 13 101 10 [1,0,2,9,4,7,0,0,6,0,5,3] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step55260 : Forces 13 101 10 [1,0,2,0,4,7,9,0,6,0,5,3] [] Required := by
  refine priced 10002 [(243,p 0x19314932620e290612828f1c831a3082),(382,p 0x19314932520e250612828f1c831a3082),(417,p 0x64c524990838b10830e1882),(521,p 0x529421080e1882)] ?_
  decide +kernel

theorem step55261 : Forces 13 101 10 [1,0,2,0,4,7,0,9,6,0,5,3] [] Required := by
  refine priced 9999 [(185,p 0x19314918a41324e612728f1c831a3082),(926,p 0x19314918a41324e610728d1883122082),(556,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step55262 : Forces 13 101 10 [1,0,2,0,4,7,0,0,6,9,5,3] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step24886 : Forces 13 101 9 [1,0,2,0,4,7,0,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step55257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55258⟩, True.intro⟩, step55259⟩, True.intro⟩, True.intro⟩, step55260⟩, step55261⟩, True.intro⟩, step55262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11180 : Forces 13 101 8 [1,0,2,0,4,7,0,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24886
  decide +kernel

theorem step55263 : Forces 13 101 10 [1,0,2,0,4,0,7,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step352925 : Forces 13 101 14 [1,9,2,0,4,0,7,0,6,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step352926 : Forces 13 101 14 [1,9,2,13,4,0,7,0,6,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step405812 : Forces 13 101 15 [1,9,2,0,4,13,7,0,6,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405813 : Forces 13 101 15 [1,9,2,14,4,13,7,0,6,0,5,3] [] Required := by
  refine collision 2 5 5 7 20 ?_
  decide +kernel

theorem step405814 : Forces 13 101 15 [1,9,2,0,4,13,7,14,6,0,5,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step405815 : Forces 13 101 15 [1,9,2,0,4,13,7,0,6,14,5,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352927 : Forces 13 101 14 [1,9,2,0,4,13,7,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step405812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405814⟩, True.intro⟩, step405815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405816 : Forces 13 101 15 [1,9,2,0,4,0,7,13,6,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405817 : Forces 13 101 15 [1,9,2,14,4,0,7,13,6,0,5,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step432887 : Forces 13 101 16 [1,9,2,0,4,14,7,13,6,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432888 : Forces 13 101 16 [1,9,2,15,4,14,7,13,6,0,5,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step432889 : Forces 13 101 16 [1,9,2,0,4,14,7,13,6,15,5,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step405818 : Forces 13 101 15 [1,9,2,0,4,14,7,13,6,0,5,3] [] Required := by
  refine splitGap ?_ step432887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405819 : Forces 13 101 15 [1,9,2,0,4,0,7,13,6,14,5,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step352928 : Forces 13 101 14 [1,9,2,0,4,0,7,13,6,0,5,3] [] Required := by
  refine splitGap ?_ step405816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405817⟩, True.intro⟩, step405818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352929 : Forces 13 101 14 [1,9,2,0,4,0,7,0,6,13,5,3] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step261928 : Forces 13 101 13 [1,9,2,0,4,0,7,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step352925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352926⟩, True.intro⟩, step352927⟩, True.intro⟩, step352928⟩, True.intro⟩, step352929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173660 : Forces 13 101 12 [1,9,2,0,4,0,7,0,6,0,5,3] [] Required := by
  refine advance 0 3 ?_ step261928
  decide +kernel

theorem step107152 : Forces 13 101 11 [1,9,2,0,4,0,7,0,6,0,5,3] [] Required := by
  refine advance 1 3 ?_ step173660
  decide +kernel

theorem step55264 : Forces 13 101 10 [1,9,2,0,4,0,7,0,6,0,5,3] [] Required := by
  refine advance 0 2 ?_ step107152
  decide +kernel

theorem step55265 : Forces 13 101 10 [1,0,2,9,4,0,7,0,6,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107153 : Forces 13 101 11 [1,0,2,0,4,9,7,0,6,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step107154 : Forces 13 101 11 [1,10,2,0,4,9,7,0,6,0,5,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step107155 : Forces 13 101 11 [1,0,2,10,4,9,7,0,6,0,5,3] [] Required := by
  refine collision 2 5 5 7 16 ?_
  decide +kernel

theorem step107156 : Forces 13 101 11 [1,0,2,0,4,9,7,10,6,0,5,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step107157 : Forces 13 101 11 [1,0,2,0,4,9,7,0,6,10,5,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55266 : Forces 13 101 10 [1,0,2,0,4,9,7,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step107153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107154⟩, True.intro⟩, step107155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107156⟩, True.intro⟩, step107157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55267 : Forces 13 101 10 [1,0,2,0,4,0,7,9,6,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step55268 : Forces 13 101 10 [1,0,2,0,4,0,7,0,6,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step24887 : Forces 13 101 9 [1,0,2,0,4,0,7,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step55263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55264⟩, True.intro⟩, step55265⟩, True.intro⟩, step55266⟩, True.intro⟩, step55267⟩, True.intro⟩, step55268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11181 : Forces 13 101 8 [1,0,2,0,4,0,7,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step24887
  decide +kernel

theorem step11182 : Forces 13 101 8 [1,0,2,0,4,0,0,7,6,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11183 : Forces 13 101 8 [1,0,2,0,4,0,0,0,6,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step4467 : Forces 13 101 7 [1,0,2,0,4,0,0,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step11177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11178⟩, True.intro⟩, step11179⟩, True.intro⟩, step11180⟩, step11181⟩, step11182⟩, True.intro⟩, step11183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4468 : Forces 13 101 7 [1,0,2,0,4,0,0,0,0,6,5,3] [] Required := by
  refine priced 10000 [(536,p 0x32caa890628d1883162882),(89,p 0x32aa288e628b14830e1882),(446,p 0x2e9a288e628b14830e1882),(179,p 0x2e9a278e628b14830e1882),(446,p 0x2a9a278e628b14830e1882),(268,p 0x4d144d18c50e1882)] ?_
  decide +kernel

theorem step1565 : Forces 13 101 6 [1,0,2,0,4,0,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step4461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4462⟩, True.intro⟩, step4463⟩, True.intro⟩, step4464⟩, step4465⟩, step4466⟩, step4467⟩, step4468⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
