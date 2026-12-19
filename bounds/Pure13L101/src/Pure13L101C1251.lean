import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37493 : Forces 13 101 9 [1,0,5,0,7,3,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step37494 : Forces 13 101 9 [1,8,5,0,7,3,0,0,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step37495 : Forces 13 101 9 [1,0,5,8,7,3,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step78861 : Forces 13 101 10 [1,0,5,0,7,3,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step78862 : Forces 13 101 10 [1,9,5,0,7,3,8,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step78863 : Forces 13 101 10 [1,0,5,9,7,3,8,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step78864 : Forces 13 101 10 [1,0,5,0,7,3,8,9,0,0,4,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step308949 : Forces 13 101 13 [1,0,5,0,7,3,8,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step308950 : Forces 13 101 13 [1,12,5,0,7,3,8,0,9,0,4,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step308951 : Forces 13 101 13 [1,0,5,12,7,3,8,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step308952 : Forces 13 101 13 [1,0,5,0,7,3,8,12,9,0,4,2] [] Required := by
  refine priced 10001 [(465,p 0xc98a48c520628e314618a29320831e3882),(233,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step308953 : Forces 13 101 13 [1,0,5,0,7,3,8,0,9,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step216186 : Forces 13 101 12 [1,0,5,0,7,3,8,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step308949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step308950⟩, True.intro⟩, step308951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308952⟩, True.intro⟩, step308953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139177 : Forces 13 101 11 [1,0,5,0,7,3,8,0,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step216186
  decide +kernel

theorem step78865 : Forces 13 101 10 [1,0,5,0,7,3,8,0,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step139177
  decide +kernel

theorem step78866 : Forces 13 101 10 [1,0,5,0,7,3,8,0,0,9,4,2] [] Required := by
  refine priced 10002 [(294,p 0xcaa420e210610828d1883122082),(1177,p 0xcaa420e210610828d18830e1882),(588,p 0x26421010840e1882),(588,p 0x1321080a1082)] ?_
  decide +kernel

theorem step37496 : Forces 13 101 9 [1,0,5,0,7,3,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78862⟩, True.intro⟩, step78863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78864⟩, step78865⟩, step78866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78867 : Forces 13 101 10 [1,0,5,0,7,3,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step78868 : Forces 13 101 10 [1,9,5,0,7,3,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step78869 : Forces 13 101 10 [1,0,5,9,7,3,0,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step78870 : Forces 13 101 10 [1,0,5,0,7,3,9,8,0,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0624e312614929320831e3882),(357,p 0x653252812938b10830e1882),(1072,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step216187 : Forces 13 101 12 [1,0,5,0,7,3,0,8,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step216188 : Forces 13 101 12 [1,11,5,0,7,3,0,8,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step216189 : Forces 13 101 12 [1,0,5,11,7,3,0,8,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step216190 : Forces 13 101 12 [1,0,5,0,7,3,11,8,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step216191 : Forces 13 101 12 [1,0,5,0,7,3,0,8,9,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step139178 : Forces 13 101 11 [1,0,5,0,7,3,0,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step216187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216188⟩, True.intro⟩, step216189⟩, True.intro⟩, True.intro⟩, step216190⟩, True.intro⟩, True.intro⟩, step216191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78871 : Forces 13 101 10 [1,0,5,0,7,3,0,8,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step139178
  decide +kernel

theorem step216192 : Forces 13 101 12 [1,0,5,0,7,3,0,8,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step216193 : Forces 13 101 12 [1,11,5,0,7,3,0,8,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step216194 : Forces 13 101 12 [1,0,5,11,7,3,0,8,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step216195 : Forces 13 101 12 [1,0,5,0,7,3,11,8,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step216196 : Forces 13 101 12 [1,0,5,0,7,3,0,8,11,9,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step139179 : Forces 13 101 11 [1,0,5,0,7,3,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step216192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216193⟩, True.intro⟩, step216194⟩, True.intro⟩, True.intro⟩, step216195⟩, True.intro⟩, step216196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78872 : Forces 13 101 10 [1,0,5,0,7,3,0,8,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step139179
  decide +kernel

theorem step37497 : Forces 13 101 9 [1,0,5,0,7,3,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step78867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78868⟩, True.intro⟩, step78869⟩, True.intro⟩, True.intro⟩, step78870⟩, True.intro⟩, step78871⟩, step78872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78873 : Forces 13 101 10 [1,0,5,0,7,3,0,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step78874 : Forces 13 101 10 [1,9,5,0,7,3,0,0,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step78875 : Forces 13 101 10 [1,0,5,9,7,3,0,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step216197 : Forces 13 101 12 [1,0,5,0,7,3,9,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step216198 : Forces 13 101 12 [1,11,5,0,7,3,9,0,8,0,4,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step216199 : Forces 13 101 12 [1,0,5,11,7,3,9,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step216200 : Forces 13 101 12 [1,0,5,0,7,3,9,11,8,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step216201 : Forces 13 101 12 [1,0,5,0,7,3,9,0,8,11,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step139180 : Forces 13 101 11 [1,0,5,0,7,3,9,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step216197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216198⟩, True.intro⟩, step216199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216200⟩, True.intro⟩, step216201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78876 : Forces 13 101 10 [1,0,5,0,7,3,9,0,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step139180
  decide +kernel

theorem step216202 : Forces 13 101 12 [1,0,5,0,7,3,0,9,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step216203 : Forces 13 101 12 [1,11,5,0,7,3,0,9,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step216204 : Forces 13 101 12 [1,0,5,11,7,3,0,9,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step216205 : Forces 13 101 12 [1,0,5,0,7,3,11,9,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step216206 : Forces 13 101 12 [1,0,5,0,7,3,0,9,8,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step139181 : Forces 13 101 11 [1,0,5,0,7,3,0,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step216202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216203⟩, True.intro⟩, step216204⟩, True.intro⟩, True.intro⟩, step216205⟩, True.intro⟩, True.intro⟩, step216206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78877 : Forces 13 101 10 [1,0,5,0,7,3,0,9,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step139181
  decide +kernel

theorem step78878 : Forces 13 101 10 [1,0,5,0,7,3,0,0,8,9,4,2] [] Required := by
  refine priced 10001 [(833,p 0x5d120e60e728d14830e1882),(834,p 0x4d11ce60e728d14830e1882),(833,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step37498 : Forces 13 101 9 [1,0,5,0,7,3,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step78873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78874⟩, True.intro⟩, step78875⟩, True.intro⟩, True.intro⟩, step78876⟩, step78877⟩, True.intro⟩, step78878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78879 : Forces 13 101 10 [1,0,5,0,7,3,0,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step78880 : Forces 13 101 10 [1,9,5,0,7,3,0,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step78881 : Forces 13 101 10 [1,0,5,9,7,3,0,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step78882 : Forces 13 101 10 [1,0,5,0,7,3,9,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step216207 : Forces 13 101 12 [1,0,5,0,7,3,0,9,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step216208 : Forces 13 101 12 [1,11,5,0,7,3,0,9,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step216209 : Forces 13 101 12 [1,0,5,11,7,3,0,9,0,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step216210 : Forces 13 101 12 [1,0,5,0,7,3,11,9,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216211 : Forces 13 101 12 [1,0,5,0,7,3,0,9,11,8,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step139182 : Forces 13 101 11 [1,0,5,0,7,3,0,9,0,8,4,2] [] Required := by
  refine splitGap ?_ step216207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216208⟩, True.intro⟩, step216209⟩, True.intro⟩, True.intro⟩, step216210⟩, True.intro⟩, step216211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78883 : Forces 13 101 10 [1,0,5,0,7,3,0,9,0,8,4,2] [] Required := by
  refine advance 4 6 ?_ step139182
  decide +kernel

theorem step78884 : Forces 13 101 10 [1,0,5,0,7,3,0,0,9,8,4,2] [] Required := by
  refine priced 10001 [(833,p 0x5d120e60e728d14830e1882),(834,p 0x4d11ce60e728d14830e1882),(833,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step37499 : Forces 13 101 9 [1,0,5,0,7,3,0,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step78879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78880⟩, True.intro⟩, step78881⟩, True.intro⟩, True.intro⟩, step78882⟩, step78883⟩, step78884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16853 : Forces 13 101 8 [1,0,5,0,7,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step37493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37494⟩, True.intro⟩, step37495⟩, True.intro⟩, True.intro⟩, step37496⟩, step37497⟩, step37498⟩, step37499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37500 : Forces 13 101 9 [1,0,5,0,0,3,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step37501 : Forces 13 101 9 [1,8,5,0,0,3,7,0,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step78885 : Forces 13 101 10 [1,0,5,8,0,3,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step78886 : Forces 13 101 10 [1,9,5,8,0,3,7,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step78887 : Forces 13 101 10 [1,0,5,8,9,3,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step216212 : Forces 13 101 12 [1,0,5,8,0,3,7,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step216213 : Forces 13 101 12 [1,11,5,8,0,3,7,9,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step216214 : Forces 13 101 12 [1,0,5,8,11,3,7,9,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step216215 : Forces 13 101 12 [1,0,5,8,0,3,7,9,11,0,4,2] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e314626494820a31e3882),(313,p 0x1931491e314818a3122082),(833,p 0xc98a48f18a4122082),(312,p 0xc96a48f18a4122082)] ?_
  decide +kernel

theorem step216216 : Forces 13 101 12 [1,0,5,8,0,3,7,9,0,11,4,2] [] Required := by
  refine priced 9998 [(517,p 0x64c4a0624e312626414820a31a3082),(1207,p 0x4a5214a50e1882)] ?_
  decide +kernel

theorem step139183 : Forces 13 101 11 [1,0,5,8,0,3,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step216212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216213⟩, True.intro⟩, True.intro⟩, step216214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216215⟩, step216216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78888 : Forces 13 101 10 [1,0,5,8,0,3,7,9,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step139183
  decide +kernel

theorem step78889 : Forces 13 101 10 [1,0,5,8,0,3,7,0,9,0,4,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step78890 : Forces 13 101 10 [1,0,5,8,0,3,7,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step37502 : Forces 13 101 9 [1,0,5,8,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78886⟩, True.intro⟩, True.intro⟩, step78887⟩, True.intro⟩, True.intro⟩, step78888⟩, step78889⟩, step78890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78891 : Forces 13 101 10 [1,0,5,0,8,3,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step78892 : Forces 13 101 10 [1,9,5,0,8,3,7,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step78893 : Forces 13 101 10 [1,0,5,9,8,3,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step78894 : Forces 13 101 10 [1,0,5,0,8,3,7,9,0,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0624e312614929320831e3882),(357,p 0x653252812938b10830e1882),(1072,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step308954 : Forces 13 101 13 [1,0,5,0,8,3,7,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step308955 : Forces 13 101 13 [1,12,5,0,8,3,7,0,9,0,4,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step308956 : Forces 13 101 13 [1,0,5,12,8,3,7,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step308957 : Forces 13 101 13 [1,0,5,0,8,3,7,12,9,0,4,2] [] Required := by
  refine priced 10001 [(465,p 0xc98a48c520628e314618a29320831e3882),(233,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step308958 : Forces 13 101 13 [1,0,5,0,8,3,7,0,9,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step216217 : Forces 13 101 12 [1,0,5,0,8,3,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step308954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step308955⟩, True.intro⟩, step308956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308957⟩, True.intro⟩, step308958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139184 : Forces 13 101 11 [1,0,5,0,8,3,7,0,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step216217
  decide +kernel

theorem step78895 : Forces 13 101 10 [1,0,5,0,8,3,7,0,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step139184
  decide +kernel

theorem step78896 : Forces 13 101 10 [1,0,5,0,8,3,7,0,0,9,4,2] [] Required := by
  refine priced 10002 [(294,p 0xcaa420e210610828d1883122082),(1177,p 0xcaa420e210610828d18830e1882),(588,p 0x26421010840e1882),(588,p 0x1321080a1082)] ?_
  decide +kernel

theorem step37503 : Forces 13 101 9 [1,0,5,0,8,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78892⟩, True.intro⟩, step78893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78894⟩, step78895⟩, step78896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37504 : Forces 13 101 9 [1,0,5,0,0,3,7,8,0,0,4,2] [] Required := by
  refine priced 10003 [(214,p 0x32c98940c49c624c4d120831e3882),(179,p 0x32c98940c49c624c4d11c831a3082),(250,p 0x32a92940949c4a4c3cb1083122082),(1036,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step78897 : Forces 13 101 10 [1,0,5,0,0,3,7,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step78898 : Forces 13 101 10 [1,9,5,0,0,3,7,0,8,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step78899 : Forces 13 101 10 [1,0,5,9,0,3,7,0,8,0,4,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step216218 : Forces 13 101 12 [1,0,5,0,9,3,7,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step216219 : Forces 13 101 12 [1,11,5,0,9,3,7,0,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step216220 : Forces 13 101 12 [1,0,5,11,9,3,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step216221 : Forces 13 101 12 [1,0,5,0,9,3,7,11,8,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step216222 : Forces 13 101 12 [1,0,5,0,9,3,7,0,8,11,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step139185 : Forces 13 101 11 [1,0,5,0,9,3,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step216218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216219⟩, True.intro⟩, step216220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216221⟩, True.intro⟩, step216222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78900 : Forces 13 101 10 [1,0,5,0,9,3,7,0,8,0,4,2] [] Required := by
  refine advance 5 7 ?_ step139185
  decide +kernel

theorem step78901 : Forces 13 101 10 [1,0,5,0,0,3,7,9,8,0,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c524529044d1483122082),(185,p 0x3262923cd1083122082),(185,p 0x3252923c910830e1882),(371,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step78902 : Forces 13 101 10 [1,0,5,0,0,3,7,0,8,9,4,2] [] Required := by
  refine priced 10002 [(667,p 0x54941c4a0c3cd1483122082),(333,p 0x4c941c420c3cd1083122082),(667,p 0x4c941c420c3cd10830e1882),(333,p 0x42103c910830e1882)] ?_
  decide +kernel

theorem step37505 : Forces 13 101 9 [1,0,5,0,0,3,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step78897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78898⟩, True.intro⟩, step78899⟩, step78900⟩, True.intro⟩, True.intro⟩, step78901⟩, True.intro⟩, step78902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78903 : Forces 13 101 10 [1,0,5,0,0,3,7,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step78904 : Forces 13 101 10 [1,9,5,0,0,3,7,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step78905 : Forces 13 101 10 [1,0,5,9,0,3,7,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step78906 : Forces 13 101 10 [1,0,5,0,9,3,7,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step78907 : Forces 13 101 10 [1,0,5,0,0,3,7,9,0,8,4,2] [] Required := by
  refine priced 3335 [(139,p 0xc98940c49c624c4d120831a3082),(486,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step78908 : Forces 13 101 10 [1,0,5,0,0,3,7,0,9,8,4,2] [] Required := by
  refine priced 10000 [(476,p 0x54941c4a0c44f1883122082),(238,p 0x54941c4a0c3cd1083122082),(476,p 0x4c941c420c3cd1083122082),(715,p 0x44841c420c3c910830e1882)] ?_
  decide +kernel

theorem step37506 : Forces 13 101 9 [1,0,5,0,0,3,7,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step78903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78904⟩, True.intro⟩, step78905⟩, step78906⟩, True.intro⟩, True.intro⟩, step78907⟩, step78908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16854 : Forces 13 101 8 [1,0,5,0,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step37500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37501⟩, True.intro⟩, step37502⟩, step37503⟩, True.intro⟩, True.intro⟩, step37504⟩, step37505⟩, step37506⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
