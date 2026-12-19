import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30829 : Forces 13 101 9 [1,0,7,0,4,0,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step120044 : Forces 13 101 11 [1,8,7,0,4,0,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step120045 : Forces 13 101 11 [1,8,7,10,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step191117 : Forces 13 101 12 [1,8,7,0,4,10,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191118 : Forces 13 101 12 [1,8,7,11,4,10,0,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step279061 : Forces 13 101 13 [1,8,7,0,4,10,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step279062 : Forces 13 101 13 [1,8,7,12,4,10,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step363062 : Forces 13 101 14 [1,8,7,0,4,10,11,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363063 : Forces 13 101 14 [1,8,7,13,4,10,11,12,6,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step363064 : Forces 13 101 14 [1,8,7,0,4,10,11,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279063 : Forces 13 101 13 [1,8,7,0,4,10,11,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step363062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279064 : Forces 13 101 13 [1,8,7,0,4,10,11,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191119 : Forces 13 101 12 [1,8,7,0,4,10,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279063⟩, True.intro⟩, step279064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279065 : Forces 13 101 13 [1,8,7,0,4,10,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279066 : Forces 13 101 13 [1,8,7,12,4,10,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step363065 : Forces 13 101 14 [1,8,7,0,4,10,12,11,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363066 : Forces 13 101 14 [1,8,7,13,4,10,12,11,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step363067 : Forces 13 101 14 [1,8,7,0,4,10,12,11,6,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step279067 : Forces 13 101 13 [1,8,7,0,4,10,12,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step363065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279068 : Forces 13 101 13 [1,8,7,0,4,10,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191120 : Forces 13 101 12 [1,8,7,0,4,10,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step279065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279066⟩, True.intro⟩, True.intro⟩, step279067⟩, True.intro⟩, True.intro⟩, step279068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191121 : Forces 13 101 12 [1,8,7,0,4,10,0,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120046 : Forces 13 101 11 [1,8,7,0,4,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191118⟩, True.intro⟩, True.intro⟩, step191119⟩, step191120⟩, True.intro⟩, step191121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191122 : Forces 13 101 12 [1,8,7,0,4,0,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step191123 : Forces 13 101 12 [1,8,7,11,4,0,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step191124 : Forces 13 101 12 [1,8,7,0,4,11,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step279069 : Forces 13 101 13 [1,8,7,0,4,0,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step279070 : Forces 13 101 13 [1,8,7,12,4,0,10,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step279071 : Forces 13 101 13 [1,8,7,0,4,12,10,11,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279072 : Forces 13 101 13 [1,8,7,0,4,0,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191125 : Forces 13 101 12 [1,8,7,0,4,0,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step279069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279070⟩, True.intro⟩, step279071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191126 : Forces 13 101 12 [1,8,7,0,4,0,10,0,6,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120047 : Forces 13 101 11 [1,8,7,0,4,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191123⟩, True.intro⟩, step191124⟩, True.intro⟩, step191125⟩, True.intro⟩, step191126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120048 : Forces 13 101 11 [1,8,7,0,4,0,0,10,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step120049 : Forces 13 101 11 [1,8,7,0,4,0,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65255 : Forces 13 101 10 [1,8,7,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120045⟩, True.intro⟩, step120046⟩, step120047⟩, step120048⟩, True.intro⟩, step120049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30830 : Forces 13 101 9 [1,8,7,0,4,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65255
  decide +kernel

theorem step30831 : Forces 13 101 9 [1,0,7,8,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step65256 : Forces 13 101 10 [1,0,7,0,4,8,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step191127 : Forces 13 101 12 [1,9,7,0,4,8,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191128 : Forces 13 101 12 [1,9,7,11,4,8,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step363068 : Forces 13 101 14 [1,9,7,0,4,8,11,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363069 : Forces 13 101 14 [1,9,7,13,4,8,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step363070 : Forces 13 101 14 [1,9,7,0,4,8,11,13,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step363071 : Forces 13 101 14 [1,9,7,0,4,8,11,0,6,13,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step279073 : Forces 13 101 13 [1,9,7,0,4,8,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363070⟩, True.intro⟩, step363071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191129 : Forces 13 101 12 [1,9,7,0,4,8,11,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279073
  decide +kernel

theorem step191130 : Forces 13 101 12 [1,9,7,0,4,8,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step191131 : Forces 13 101 12 [1,9,7,0,4,8,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120050 : Forces 13 101 11 [1,9,7,0,4,8,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191128⟩, True.intro⟩, True.intro⟩, step191129⟩, step191130⟩, True.intro⟩, step191131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65257 : Forces 13 101 10 [1,9,7,0,4,8,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120050
  decide +kernel

theorem step65258 : Forces 13 101 10 [1,0,7,9,4,8,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step120051 : Forces 13 101 11 [1,0,7,0,4,8,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120052 : Forces 13 101 11 [1,10,7,0,4,8,9,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step120053 : Forces 13 101 11 [1,0,7,10,4,8,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step120054 : Forces 13 101 11 [1,0,7,0,4,8,9,10,6,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step120055 : Forces 13 101 11 [1,0,7,0,4,8,9,0,6,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65259 : Forces 13 101 10 [1,0,7,0,4,8,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120052⟩, True.intro⟩, step120053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120054⟩, True.intro⟩, step120055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120056 : Forces 13 101 11 [1,0,7,0,4,8,0,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step363072 : Forces 13 101 14 [1,10,7,0,4,8,0,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363073 : Forces 13 101 14 [1,10,7,13,4,8,0,9,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step411159 : Forces 13 101 15 [1,10,7,0,4,8,13,9,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411160 : Forces 13 101 15 [1,10,7,14,4,8,13,9,6,0,2,3] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step411161 : Forces 13 101 15 [1,10,7,0,4,8,13,9,6,14,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step363074 : Forces 13 101 14 [1,10,7,0,4,8,13,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step411159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363075 : Forces 13 101 14 [1,10,7,0,4,8,0,9,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279074 : Forces 13 101 13 [1,10,7,0,4,8,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step363072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363073⟩, True.intro⟩, True.intro⟩, step363074⟩, True.intro⟩, True.intro⟩, step363075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191132 : Forces 13 101 12 [1,10,7,0,4,8,0,9,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279074
  decide +kernel

theorem step120057 : Forces 13 101 11 [1,10,7,0,4,8,0,9,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step191132
  decide +kernel

theorem step120058 : Forces 13 101 11 [1,0,7,10,4,8,0,9,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step120059 : Forces 13 101 11 [1,0,7,0,4,8,10,9,6,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step120060 : Forces 13 101 11 [1,0,7,0,4,8,0,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65260 : Forces 13 101 10 [1,0,7,0,4,8,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step120056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120057⟩, True.intro⟩, step120058⟩, True.intro⟩, True.intro⟩, step120059⟩, True.intro⟩, True.intro⟩, step120060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65261 : Forces 13 101 10 [1,0,7,0,4,8,0,0,6,9,2,3] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30832 : Forces 13 101 9 [1,0,7,0,4,8,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65257⟩, True.intro⟩, step65258⟩, True.intro⟩, True.intro⟩, step65259⟩, step65260⟩, True.intro⟩, step65261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65262 : Forces 13 101 10 [1,0,7,0,4,0,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step191133 : Forces 13 101 12 [1,9,7,0,4,0,8,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step191134 : Forces 13 101 12 [1,9,7,11,4,0,8,0,6,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99262873103986),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step279075 : Forces 13 101 13 [1,9,7,0,4,11,8,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step279076 : Forces 13 101 13 [1,9,7,12,4,11,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step363076 : Forces 13 101 14 [1,9,7,0,4,11,8,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363077 : Forces 13 101 14 [1,9,7,13,4,11,8,12,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step363078 : Forces 13 101 14 [1,9,7,0,4,11,8,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279077 : Forces 13 101 13 [1,9,7,0,4,11,8,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step363076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279078 : Forces 13 101 13 [1,9,7,0,4,11,8,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191135 : Forces 13 101 12 [1,9,7,0,4,11,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279077⟩, True.intro⟩, step279078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191136 : Forces 13 101 12 [1,9,7,0,4,0,8,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step191137 : Forces 13 101 12 [1,9,7,0,4,0,8,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120061 : Forces 13 101 11 [1,9,7,0,4,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191134⟩, True.intro⟩, step191135⟩, True.intro⟩, step191136⟩, True.intro⟩, step191137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65263 : Forces 13 101 10 [1,9,7,0,4,0,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120061
  decide +kernel

theorem step65264 : Forces 13 101 10 [1,0,7,9,4,0,8,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step120062 : Forces 13 101 11 [1,0,7,0,4,9,8,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120063 : Forces 13 101 11 [1,10,7,0,4,9,8,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step120064 : Forces 13 101 11 [1,0,7,10,4,9,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step120065 : Forces 13 101 11 [1,0,7,0,4,9,8,10,6,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step120066 : Forces 13 101 11 [1,0,7,0,4,9,8,0,6,10,2,3] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step65265 : Forces 13 101 10 [1,0,7,0,4,9,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120063⟩, True.intro⟩, step120064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120065⟩, True.intro⟩, step120066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65266 : Forces 13 101 10 [1,0,7,0,4,0,8,9,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65267 : Forces 13 101 10 [1,0,7,0,4,0,8,0,6,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30833 : Forces 13 101 9 [1,0,7,0,4,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65263⟩, True.intro⟩, step65264⟩, True.intro⟩, step65265⟩, True.intro⟩, step65266⟩, True.intro⟩, step65267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65268 : Forces 13 101 10 [1,0,7,0,4,0,0,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step191138 : Forces 13 101 12 [1,9,7,0,4,0,0,8,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step191139 : Forces 13 101 12 [1,9,7,11,4,0,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step279079 : Forces 13 101 13 [1,9,7,0,4,11,0,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279080 : Forces 13 101 13 [1,9,7,12,4,11,0,8,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step363079 : Forces 13 101 14 [1,9,7,0,4,11,12,8,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363080 : Forces 13 101 14 [1,9,7,13,4,11,12,8,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step363081 : Forces 13 101 14 [1,9,7,0,4,11,12,8,6,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279081 : Forces 13 101 13 [1,9,7,0,4,11,12,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step363079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279082 : Forces 13 101 13 [1,9,7,0,4,11,0,8,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191140 : Forces 13 101 12 [1,9,7,0,4,11,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step279079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279080⟩, True.intro⟩, True.intro⟩, step279081⟩, True.intro⟩, True.intro⟩, step279082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279083 : Forces 13 101 13 [1,9,7,0,4,0,11,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step279084 : Forces 13 101 13 [1,9,7,12,4,0,11,8,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step279085 : Forces 13 101 13 [1,9,7,0,4,12,11,8,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step279086 : Forces 13 101 13 [1,9,7,0,4,0,11,8,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191141 : Forces 13 101 12 [1,9,7,0,4,0,11,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step279083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279084⟩, True.intro⟩, step279085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191142 : Forces 13 101 12 [1,9,7,0,4,0,0,8,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120067 : Forces 13 101 11 [1,9,7,0,4,0,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step191138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191139⟩, True.intro⟩, step191140⟩, step191141⟩, True.intro⟩, True.intro⟩, step191142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65269 : Forces 13 101 10 [1,9,7,0,4,0,0,8,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120067
  decide +kernel

theorem step65270 : Forces 13 101 10 [1,0,7,9,4,0,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c5209a6418a1cc4162882)] ?_
  decide +kernel

theorem step65271 : Forces 13 101 10 [1,0,7,0,4,9,0,8,6,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step65272 : Forces 13 101 10 [1,0,7,0,4,0,9,8,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65273 : Forces 13 101 10 [1,0,7,0,4,0,0,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30834 : Forces 13 101 9 [1,0,7,0,4,0,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step65268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65269⟩, True.intro⟩, step65270⟩, True.intro⟩, step65271⟩, step65272⟩, True.intro⟩, True.intro⟩, step65273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30835 : Forces 13 101 9 [1,0,7,0,4,0,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0xba678e628d14830e1882),(1250,p 0x9a278c628b14830e1882),(417,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step14089 : Forces 13 101 8 [1,0,7,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30830⟩, True.intro⟩, step30831⟩, True.intro⟩, step30832⟩, step30833⟩, step30834⟩, True.intro⟩, step30835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30836 : Forces 13 101 9 [1,0,0,7,4,0,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step120068 : Forces 13 101 11 [1,8,0,7,4,0,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step120069 : Forces 13 101 11 [1,8,10,7,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step120070 : Forces 13 101 11 [1,8,0,7,4,10,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(909,p 0x19314932992730839439c834518828c2),(182,p 0xc98a49344739839ca2c318818c2),(364,p 0x2d4a2239ce),(727,p 0x39ce)] ?_
  decide +kernel

theorem step279087 : Forces 13 101 13 [1,8,0,7,4,0,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step279088 : Forces 13 101 13 [1,8,12,7,4,0,10,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step363082 : Forces 13 101 14 [1,8,0,7,4,12,10,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363083 : Forces 13 101 14 [1,8,13,7,4,12,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step363084 : Forces 13 101 14 [1,8,0,7,4,12,10,13,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step411162 : Forces 13 101 15 [1,8,0,7,4,12,10,0,6,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step411163 : Forces 13 101 15 [1,8,14,7,4,12,10,0,6,13,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step411164 : Forces 13 101 15 [1,8,0,7,4,12,10,14,6,13,2,3] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step363085 : Forces 13 101 14 [1,8,0,7,4,12,10,0,6,13,2,3] [] Required := by
  refine splitGap ?_ step411162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279089 : Forces 13 101 13 [1,8,0,7,4,12,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363084⟩, True.intro⟩, step363085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279090 : Forces 13 101 13 [1,8,0,7,4,0,10,12,6,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step363086 : Forces 13 101 14 [1,8,0,7,4,0,10,0,6,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step363087 : Forces 13 101 14 [1,8,13,7,4,0,10,0,6,12,2,3] [] Required := by
  refine collision 2 4 8 11 20 ?_
  decide +kernel

theorem step363088 : Forces 13 101 14 [1,8,0,7,4,13,10,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step363089 : Forces 13 101 14 [1,8,0,7,4,0,10,13,6,12,2,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step279091 : Forces 13 101 13 [1,8,0,7,4,0,10,0,6,12,2,3] [] Required := by
  refine splitGap ?_ step363086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363087⟩, True.intro⟩, True.intro⟩, step363088⟩, True.intro⟩, step363089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191143 : Forces 13 101 12 [1,8,0,7,4,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279088⟩, True.intro⟩, True.intro⟩, step279089⟩, True.intro⟩, step279090⟩, True.intro⟩, step279091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120071 : Forces 13 101 11 [1,8,0,7,4,0,10,0,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step191143
  decide +kernel

theorem step120072 : Forces 13 101 11 [1,8,0,7,4,0,0,10,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step120073 : Forces 13 101 11 [1,8,0,7,4,0,0,0,6,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x65344731439882c518828c2),(1,p 0x44f34631418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step65274 : Forces 13 101 10 [1,8,0,7,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120069⟩, True.intro⟩, True.intro⟩, step120070⟩, step120071⟩, step120072⟩, True.intro⟩, step120073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30837 : Forces 13 101 9 [1,8,0,7,4,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65274
  decide +kernel

theorem step30838 : Forces 13 101 9 [1,0,8,7,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step30839 : Forces 13 101 9 [1,0,0,7,4,8,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(864,p 0x32629265324e61072873906962882),(124,p 0x3262924d320e60e72873905922082),(247,p 0x1931492688e730739448a1082),(370,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step65275 : Forces 13 101 10 [1,0,0,7,4,0,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step279092 : Forces 13 101 13 [1,9,0,7,4,0,8,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step279093 : Forces 13 101 13 [1,9,12,7,4,0,8,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step363090 : Forces 13 101 14 [1,9,0,7,4,12,8,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363091 : Forces 13 101 14 [1,9,13,7,4,12,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step363092 : Forces 13 101 14 [1,9,0,7,4,12,8,13,6,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step363093 : Forces 13 101 14 [1,9,0,7,4,12,8,0,6,13,2,3] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step279094 : Forces 13 101 13 [1,9,0,7,4,12,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step363090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363092⟩, True.intro⟩, step363093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279095 : Forces 13 101 13 [1,9,0,7,4,0,8,12,6,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(86,p 0x64c5245a9044731439882c518828c2),(86,p 0x32629244731439882c518828c2)] ?_
  decide +kernel

theorem step279096 : Forces 13 101 13 [1,9,0,7,4,0,8,0,6,12,2,3] [] Required := by
  refine priced 25 [(1,p 0x32620e4c8314398834518828c2),(3,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step191144 : Forces 13 101 12 [1,9,0,7,4,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279093⟩, True.intro⟩, True.intro⟩, step279094⟩, True.intro⟩, step279095⟩, True.intro⟩, step279096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120074 : Forces 13 101 11 [1,9,0,7,4,0,8,0,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step191144
  decide +kernel

theorem step65276 : Forces 13 101 10 [1,9,0,7,4,0,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120074
  decide +kernel

theorem step65277 : Forces 13 101 10 [1,0,9,7,4,0,8,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step65278 : Forces 13 101 10 [1,0,0,7,4,9,8,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65279 : Forces 13 101 10 [1,0,0,7,4,0,8,9,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step65280 : Forces 13 101 10 [1,0,0,7,4,0,8,0,6,9,2,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step30840 : Forces 13 101 9 [1,0,0,7,4,0,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65276⟩, step65277⟩, True.intro⟩, True.intro⟩, step65278⟩, True.intro⟩, step65279⟩, True.intro⟩, step65280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30841 : Forces 13 101 9 [1,0,0,7,4,0,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step30842 : Forces 13 101 9 [1,0,0,7,4,0,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(625,p 0xca699062873105962882),(156,p 0xca678e62863105962882),(313,p 0x9a278c628631048e1882),(469,p 0x4d13c631438e1882),(312,p 0x44f3c631438a1082)] ?_
  decide +kernel

theorem step14090 : Forces 13 101 8 [1,0,0,7,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30837⟩, step30838⟩, True.intro⟩, True.intro⟩, step30839⟩, step30840⟩, step30841⟩, True.intro⟩, step30842⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
