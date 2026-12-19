import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step83067 : Forces 13 101 10 [1,0,7,0,0,0,5,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step221963 : Forces 13 101 12 [1,9,7,0,0,0,5,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step221964 : Forces 13 101 12 [1,9,7,11,0,0,5,3,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step315135 : Forces 13 101 13 [1,9,7,0,11,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step385417 : Forces 13 101 14 [1,9,7,12,11,0,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385418 : Forces 13 101 14 [1,9,7,12,11,13,5,3,0,0,4,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step385419 : Forces 13 101 14 [1,9,7,12,11,0,5,3,13,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step385420 : Forces 13 101 14 [1,9,7,12,11,0,5,3,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step315136 : Forces 13 101 13 [1,9,7,12,11,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385418⟩, True.intro⟩, True.intro⟩, step385419⟩, step385420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315137 : Forces 13 101 13 [1,9,7,0,11,12,5,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step385421 : Forces 13 101 14 [1,9,7,0,11,0,5,3,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step385422 : Forces 13 101 14 [1,9,7,13,11,0,5,3,12,0,4,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step385423 : Forces 13 101 14 [1,9,7,0,11,13,5,3,12,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x314a122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step385424 : Forces 13 101 14 [1,9,7,0,11,0,5,3,12,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step315138 : Forces 13 101 13 [1,9,7,0,11,0,5,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step385421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385422⟩, True.intro⟩, step385423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315139 : Forces 13 101 13 [1,9,7,0,11,0,5,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221965 : Forces 13 101 12 [1,9,7,0,11,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315136⟩, True.intro⟩, step315137⟩, True.intro⟩, True.intro⟩, step315138⟩, step315139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221966 : Forces 13 101 12 [1,9,7,0,0,11,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step221967 : Forces 13 101 12 [1,9,7,0,0,0,5,3,11,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x2d4a1e5922106)] ?_
  decide +kernel

theorem step221968 : Forces 13 101 12 [1,9,7,0,0,0,5,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143920 : Forces 13 101 11 [1,9,7,0,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221964⟩, step221965⟩, step221966⟩, True.intro⟩, True.intro⟩, step221967⟩, step221968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83068 : Forces 13 101 10 [1,9,7,0,0,0,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143920
  decide +kernel

theorem step143921 : Forces 13 101 11 [1,0,7,9,0,0,5,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step315140 : Forces 13 101 13 [1,10,7,9,0,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step385425 : Forces 13 101 14 [1,10,7,9,12,0,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385426 : Forces 13 101 14 [1,10,7,9,12,13,5,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step385427 : Forces 13 101 14 [1,10,7,9,12,0,5,3,13,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step385428 : Forces 13 101 14 [1,10,7,9,12,0,5,3,0,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step315141 : Forces 13 101 13 [1,10,7,9,12,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385426⟩, True.intro⟩, True.intro⟩, step385427⟩, step385428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315142 : Forces 13 101 13 [1,10,7,9,0,12,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step315143 : Forces 13 101 13 [1,10,7,9,0,0,5,3,12,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xc5288962948)] ?_
  decide +kernel

theorem step315144 : Forces 13 101 13 [1,10,7,9,0,0,5,3,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221969 : Forces 13 101 12 [1,10,7,9,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315141⟩, step315142⟩, True.intro⟩, True.intro⟩, step315143⟩, step315144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143922 : Forces 13 101 11 [1,10,7,9,0,0,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step221969
  decide +kernel

theorem step221970 : Forces 13 101 12 [1,0,7,9,10,0,5,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step221971 : Forces 13 101 12 [1,11,7,9,10,0,5,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step221972 : Forces 13 101 12 [1,0,7,9,10,11,5,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step221973 : Forces 13 101 12 [1,0,7,9,10,0,5,3,11,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step221974 : Forces 13 101 12 [1,0,7,9,10,0,5,3,0,11,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step143923 : Forces 13 101 11 [1,0,7,9,10,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221972⟩, True.intro⟩, True.intro⟩, step221973⟩, step221974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143924 : Forces 13 101 11 [1,0,7,9,0,10,5,3,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0624e292626414820a3162882),(1,p 0x653252812938d14a4121882),(1,p 0x653252812938d14a40e1882),(1,p 0x32992940d14a40e1882),(1,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step143925 : Forces 13 101 11 [1,0,7,9,0,0,5,3,10,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51caa641481ca3162882),(1,p 0x19314918a40c51c9a2394814a3122082)] ?_
  decide +kernel

theorem step143926 : Forces 13 101 11 [1,0,7,9,0,0,5,3,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step83069 : Forces 13 101 10 [1,0,7,9,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143922⟩, True.intro⟩, True.intro⟩, step143923⟩, step143924⟩, True.intro⟩, True.intro⟩, step143925⟩, step143926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143927 : Forces 13 101 11 [1,0,7,0,9,0,5,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step315145 : Forces 13 101 13 [1,10,7,0,9,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step385429 : Forces 13 101 14 [1,10,7,12,9,0,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385430 : Forces 13 101 14 [1,10,7,12,9,13,5,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step385431 : Forces 13 101 14 [1,10,7,12,9,0,5,3,13,0,4,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step385432 : Forces 13 101 14 [1,10,7,12,9,0,5,3,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step315146 : Forces 13 101 13 [1,10,7,12,9,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385430⟩, True.intro⟩, True.intro⟩, step385431⟩, step385432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315147 : Forces 13 101 13 [1,10,7,0,9,12,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step315148 : Forces 13 101 13 [1,10,7,0,9,0,5,3,12,0,4,2] [] Required := by
  refine priced 34 [(1,p 0xc98a48c520628e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931478a41852082902)] ?_
  decide +kernel

theorem step315149 : Forces 13 101 13 [1,10,7,0,9,0,5,3,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221975 : Forces 13 101 12 [1,10,7,0,9,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315146⟩, True.intro⟩, step315147⟩, True.intro⟩, True.intro⟩, step315148⟩, step315149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143928 : Forces 13 101 11 [1,10,7,0,9,0,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step221975
  decide +kernel

theorem step221976 : Forces 13 101 12 [1,0,7,10,9,0,5,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step221977 : Forces 13 101 12 [1,11,7,10,9,0,5,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step221978 : Forces 13 101 12 [1,0,7,10,9,11,5,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step221979 : Forces 13 101 12 [1,0,7,10,9,0,5,3,11,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step221980 : Forces 13 101 12 [1,0,7,10,9,0,5,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step143929 : Forces 13 101 11 [1,0,7,10,9,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221978⟩, True.intro⟩, True.intro⟩, step221979⟩, step221980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143930 : Forces 13 101 11 [1,0,7,0,9,10,5,3,0,0,4,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c4a0624e2d2612929120831a3082),(1765,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step143931 : Forces 13 101 11 [1,0,7,0,9,0,5,3,10,0,4,2] [] Required := by
  refine priced 10002 [(667,p 0x19314918a40c51c992628f1883162882),(666,p 0xc52888c628b10830e1882)] ?_
  decide +kernel

theorem step221981 : Forces 13 101 12 [1,0,7,0,9,0,5,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step385433 : Forces 13 101 14 [1,11,7,0,9,0,5,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step440517 : Forces 13 101 16 [1,11,7,13,9,0,5,3,0,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step440518 : Forces 13 101 16 [1,11,7,13,9,15,5,3,0,10,4,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step440519 : Forces 13 101 16 [1,11,7,13,9,0,5,3,15,10,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step422848 : Forces 13 101 15 [1,11,7,13,9,0,5,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step440517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440518⟩, True.intro⟩, True.intro⟩, step440519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385434 : Forces 13 101 14 [1,11,7,13,9,0,5,3,0,10,4,2] [] Required := by
  refine advance 9 11 ?_ step422848
  decide +kernel

theorem step385435 : Forces 13 101 14 [1,11,7,0,9,13,5,3,0,10,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step385436 : Forces 13 101 14 [1,11,7,0,9,0,5,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step315150 : Forces 13 101 13 [1,11,7,0,9,0,5,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385434⟩, True.intro⟩, step385435⟩, True.intro⟩, True.intro⟩, step385436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221982 : Forces 13 101 12 [1,11,7,0,9,0,5,3,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step315150
  decide +kernel

theorem step221983 : Forces 13 101 12 [1,0,7,11,9,0,5,3,0,10,4,2] [] Required := by
  refine priced 28 [(2,p 0x64c4a0624e4c831441881cc3162882),(1,p 0x992941118c50e1882)] ?_
  decide +kernel

theorem step221984 : Forces 13 101 12 [1,0,7,0,9,11,5,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step221985 : Forces 13 101 12 [1,0,7,0,9,0,5,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143932 : Forces 13 101 11 [1,0,7,0,9,0,5,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221982⟩, True.intro⟩, step221983⟩, True.intro⟩, step221984⟩, True.intro⟩, True.intro⟩, step221985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83070 : Forces 13 101 10 [1,0,7,0,9,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143928⟩, True.intro⟩, step143929⟩, True.intro⟩, step143930⟩, True.intro⟩, True.intro⟩, step143931⟩, step143932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83071 : Forces 13 101 10 [1,0,7,0,0,9,5,3,0,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x32c98940c49c624c4d12083162882),(1,p 0x194c94a04a4e3cb10830e1882),(6,p 0x194c94a04a4e34b10830e1882),(1,p 0xca64a5034b10830e1882)] ?_
  decide +kernel

theorem step83072 : Forces 13 101 10 [1,0,7,0,0,0,5,3,9,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf1883162882),(513,p 0x14a5112c910830e1882),(256,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step143933 : Forces 13 101 11 [1,0,7,0,0,0,5,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step143934 : Forces 13 101 11 [1,10,7,0,0,0,5,3,0,9,4,2] [] Required := by
  refine priced 5002 [(278,p 0xc98940a49c8a258a41842082102),(1111,p 0x132528225922106),(1111,p 0x162108)] ?_
  decide +kernel

theorem step143935 : Forces 13 101 11 [1,0,7,10,0,0,5,3,0,9,4,2] [] Required := by
  refine priced 10002 [(625,p 0xc98940c49c9a2414818a3162882),(625,p 0x264a5044b14a40e1882),(313,p 0x264a503cb14a40e1882),(625,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step221986 : Forces 13 101 12 [1,0,7,0,10,0,5,3,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step221987 : Forces 13 101 12 [1,11,7,0,10,0,5,3,0,9,4,2] [] Required := by
  refine priced 9999 [(385,p 0x64c4a0624e4c831468a41852082902),(384,p 0x64c4a0624e4c831468a41842082102),(3846,p 0x63182108)] ?_
  decide +kernel

theorem step221988 : Forces 13 101 12 [1,0,7,11,10,0,5,3,0,9,4,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step221989 : Forces 13 101 12 [1,0,7,0,10,11,5,3,0,9,4,2] [] Required := by
  refine priced 10005 [(455,p 0x64c4a0624e29261292912083162882),(454,p 0x992940b10830e1882),(1136,p 0x992940910830e1882)] ?_
  decide +kernel

theorem step221990 : Forces 13 101 12 [1,0,7,0,10,0,5,3,11,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step143936 : Forces 13 101 11 [1,0,7,0,10,0,5,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step221986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221987⟩, True.intro⟩, step221988⟩, True.intro⟩, step221989⟩, True.intro⟩, True.intro⟩, step221990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143937 : Forces 13 101 11 [1,0,7,0,0,10,5,3,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step143938 : Forces 13 101 11 [1,0,7,0,0,0,5,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step83073 : Forces 13 101 10 [1,0,7,0,0,0,5,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143934⟩, True.intro⟩, step143935⟩, step143936⟩, step143937⟩, True.intro⟩, True.intro⟩, step143938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39870 : Forces 13 101 9 [1,0,7,0,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83068⟩, True.intro⟩, step83069⟩, step83070⟩, step83071⟩, True.intro⟩, True.intro⟩, step83072⟩, step83073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17982 : Forces 13 101 8 [1,0,7,0,0,0,5,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step39870
  decide +kernel

theorem step83074 : Forces 13 101 10 [1,0,0,7,0,0,5,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step221991 : Forces 13 101 12 [1,9,0,7,0,0,5,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step315151 : Forces 13 101 13 [1,9,11,7,0,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step385437 : Forces 13 101 14 [1,9,11,7,12,0,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385438 : Forces 13 101 14 [1,9,11,7,12,13,5,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step385439 : Forces 13 101 14 [1,9,11,7,12,0,5,3,13,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step385440 : Forces 13 101 14 [1,9,11,7,12,0,5,3,0,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step315152 : Forces 13 101 13 [1,9,11,7,12,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385438⟩, True.intro⟩, True.intro⟩, step385439⟩, step385440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315153 : Forces 13 101 13 [1,9,11,7,0,12,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step315154 : Forces 13 101 13 [1,9,11,7,0,0,5,3,12,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step315155 : Forces 13 101 13 [1,9,11,7,0,0,5,3,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step221992 : Forces 13 101 12 [1,9,11,7,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315152⟩, step315153⟩, True.intro⟩, True.intro⟩, step315154⟩, step315155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315156 : Forces 13 101 13 [1,9,0,7,11,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step385441 : Forces 13 101 14 [1,9,12,7,11,0,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385442 : Forces 13 101 14 [1,9,12,7,11,13,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step385443 : Forces 13 101 14 [1,9,12,7,11,0,5,3,13,0,4,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step385444 : Forces 13 101 14 [1,9,12,7,11,0,5,3,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step315157 : Forces 13 101 13 [1,9,12,7,11,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385442⟩, True.intro⟩, True.intro⟩, step385443⟩, step385444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385445 : Forces 13 101 14 [1,9,0,7,11,12,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385446 : Forces 13 101 14 [1,9,13,7,11,12,5,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step385447 : Forces 13 101 14 [1,9,0,7,11,12,5,3,13,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step385448 : Forces 13 101 14 [1,9,0,7,11,12,5,3,0,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step315158 : Forces 13 101 13 [1,9,0,7,11,12,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385447⟩, step385448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315159 : Forces 13 101 13 [1,9,0,7,11,0,5,3,12,0,4,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step315160 : Forces 13 101 13 [1,9,0,7,11,0,5,3,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step221993 : Forces 13 101 12 [1,9,0,7,11,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315157⟩, True.intro⟩, True.intro⟩, step315158⟩, True.intro⟩, True.intro⟩, step315159⟩, step315160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315161 : Forces 13 101 13 [1,9,0,7,0,11,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step315162 : Forces 13 101 13 [1,9,12,7,0,11,5,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step315163 : Forces 13 101 13 [1,9,0,7,12,11,5,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step315164 : Forces 13 101 13 [1,9,0,7,0,11,5,3,12,0,4,2] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c520628e314626494844618830c2),(667,p 0x64c524629029472241482c418820c2),(2222,p 0x18c6)] ?_
  decide +kernel

theorem step315165 : Forces 13 101 13 [1,9,0,7,0,11,5,3,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step221994 : Forces 13 101 12 [1,9,0,7,0,11,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315162⟩, True.intro⟩, step315163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315164⟩, step315165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221995 : Forces 13 101 12 [1,9,0,7,0,0,5,3,11,0,4,2] [] Required := by
  refine priced 10001 [(233,p 0x19314918a40c51caa641483c518828c2),(348,p 0x19314918a40c51c9a641483c518828c2),(233,p 0x19314918a40c51c9a239482c418820c2)] ?_
  decide +kernel

theorem step315166 : Forces 13 101 13 [1,9,0,7,0,0,5,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step385449 : Forces 13 101 14 [1,9,12,7,0,0,5,3,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step422849 : Forces 13 101 15 [1,9,12,7,13,0,5,3,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422850 : Forces 13 101 15 [1,9,12,7,13,14,5,3,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step422851 : Forces 13 101 15 [1,9,12,7,13,0,5,3,14,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385450 : Forces 13 101 14 [1,9,12,7,13,0,5,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step422849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422850⟩, True.intro⟩, True.intro⟩, step422851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385451 : Forces 13 101 14 [1,9,12,7,0,13,5,3,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step385452 : Forces 13 101 14 [1,9,12,7,0,0,5,3,13,11,4,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step315167 : Forces 13 101 13 [1,9,12,7,0,0,5,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step385449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385450⟩, step385451⟩, True.intro⟩, True.intro⟩, step385452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315168 : Forces 13 101 13 [1,9,0,7,12,0,5,3,0,11,4,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c8314418834518828c2),(1539,p 0x631818c6)] ?_
  decide +kernel

theorem step315169 : Forces 13 101 13 [1,9,0,7,0,12,5,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step315170 : Forces 13 101 13 [1,9,0,7,0,0,5,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221996 : Forces 13 101 12 [1,9,0,7,0,0,5,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step315166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315167⟩, True.intro⟩, step315168⟩, step315169⟩, True.intro⟩, True.intro⟩, step315170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143939 : Forces 13 101 11 [1,9,0,7,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221992⟩, True.intro⟩, step221993⟩, step221994⟩, True.intro⟩, True.intro⟩, step221995⟩, step221996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83075 : Forces 13 101 10 [1,9,0,7,0,0,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143939
  decide +kernel

theorem step143940 : Forces 13 101 11 [1,0,9,7,0,0,5,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step315171 : Forces 13 101 13 [1,10,9,7,0,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step315172 : Forces 13 101 13 [1,10,9,7,12,0,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step315173 : Forces 13 101 13 [1,10,9,7,0,12,5,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step315174 : Forces 13 101 13 [1,10,9,7,0,0,5,3,12,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step315175 : Forces 13 101 13 [1,10,9,7,0,0,5,3,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step221997 : Forces 13 101 12 [1,10,9,7,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315172⟩, step315173⟩, True.intro⟩, True.intro⟩, step315174⟩, step315175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143941 : Forces 13 101 11 [1,10,9,7,0,0,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step221997
  decide +kernel

theorem step143942 : Forces 13 101 11 [1,0,9,7,10,0,5,3,0,0,4,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step143943 : Forces 13 101 11 [1,0,9,7,0,10,5,3,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0624e292626414820a3162882),(1,p 0x653252812938d14a4121882),(1,p 0x653252812938d14a40e1882),(1,p 0x32992940d14a40e1882),(1,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step143944 : Forces 13 101 11 [1,0,9,7,0,0,5,3,10,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51caa641481ca3162882),(1,p 0x19314918a40c51c9a2394814a3122082)] ?_
  decide +kernel

theorem step143945 : Forces 13 101 11 [1,0,9,7,0,0,5,3,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step83076 : Forces 13 101 10 [1,0,9,7,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143941⟩, True.intro⟩, True.intro⟩, step143942⟩, step143943⟩, True.intro⟩, True.intro⟩, step143944⟩, step143945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83077 : Forces 13 101 10 [1,0,0,7,9,0,5,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x32c98940c49c99062883107962882),(179,p 0x32a92940949c89062873105922082),(714,p 0xa52838a1082)] ?_
  decide +kernel

theorem step143946 : Forces 13 101 11 [1,0,0,7,0,9,5,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step315176 : Forces 13 101 13 [1,10,0,7,0,9,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step385453 : Forces 13 101 14 [1,10,12,7,0,9,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step385454 : Forces 13 101 14 [1,10,12,7,13,9,5,3,0,0,4,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step385455 : Forces 13 101 14 [1,10,12,7,0,9,5,3,13,0,4,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step385456 : Forces 13 101 14 [1,10,12,7,0,9,5,3,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step315177 : Forces 13 101 13 [1,10,12,7,0,9,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385455⟩, step385456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315178 : Forces 13 101 13 [1,10,0,7,12,9,5,3,0,0,4,2] [] Required := by
  refine priced 9997 [(357,p 0x659312818938a4984a4a44618830c2),(357,p 0x32c98940c49c4a4c3c518828c2),(1072,p 0xa52818c6)] ?_
  decide +kernel

theorem step315179 : Forces 13 101 13 [1,10,0,7,0,9,5,3,12,0,4,2] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c520628e314626494844618830c2),(667,p 0x64c524629029472241482c418820c2),(2222,p 0x18c6)] ?_
  decide +kernel

theorem step385457 : Forces 13 101 14 [1,10,0,7,0,9,5,3,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step440520 : Forces 13 101 16 [1,10,13,7,0,9,5,3,0,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step440521 : Forces 13 101 16 [1,10,13,7,15,9,5,3,0,12,4,2] [] Required := by
  refine collision 0 3 4 6 24 ?_
  decide +kernel

theorem step440522 : Forces 13 101 16 [1,10,13,7,0,9,5,3,15,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step422852 : Forces 13 101 15 [1,10,13,7,0,9,5,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step440520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385458 : Forces 13 101 14 [1,10,13,7,0,9,5,3,0,12,4,2] [] Required := by
  refine advance 5 7 ?_ step422852
  decide +kernel

theorem step385459 : Forces 13 101 14 [1,10,0,7,13,9,5,3,0,12,4,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c4a4c34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step385460 : Forces 13 101 14 [1,10,0,7,0,9,5,3,13,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step315180 : Forces 13 101 13 [1,10,0,7,0,9,5,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step385457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385458⟩, True.intro⟩, step385459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221998 : Forces 13 101 12 [1,10,0,7,0,9,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315177⟩, True.intro⟩, step315178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315179⟩, step315180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143947 : Forces 13 101 11 [1,10,0,7,0,9,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step221998
  decide +kernel

theorem step143948 : Forces 13 101 11 [1,0,10,7,0,9,5,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step143949 : Forces 13 101 11 [1,0,0,7,10,9,5,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step143950 : Forces 13 101 11 [1,0,0,7,0,9,5,3,10,0,4,2] [] Required := by
  refine priced 10005 [(148,p 0x19314918a40c51c628c4c929089a3082),(519,p 0x19314918a40c51c628c4c82905922082),(2148,p 0x529448a1082)] ?_
  decide +kernel

theorem step143951 : Forces 13 101 11 [1,0,0,7,0,9,5,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step83078 : Forces 13 101 10 [1,0,0,7,0,9,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143947⟩, step143948⟩, True.intro⟩, step143949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143950⟩, step143951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83079 : Forces 13 101 10 [1,0,0,7,0,0,5,3,9,0,4,2] [] Required := by
  refine priced 9998 [(38,p 0x326292314818a3994c82907962882),(616,p 0x326292314818a3954c82907962882),(38,p 0x326292314818a3954c82905962882),(39,p 0x326292314818a3913452905962882),(38,p 0x326292314818a3913452905922082)] ?_
  decide +kernel

theorem step83080 : Forces 13 101 10 [1,0,0,7,0,0,5,3,0,9,4,2] [] Required := by
  refine priced 10004 [(667,p 0x1931281893934482906962882),(1333,p 0x4a523c529448a1082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step39871 : Forces 13 101 9 [1,0,0,7,0,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83075⟩, step83076⟩, True.intro⟩, step83077⟩, step83078⟩, True.intro⟩, True.intro⟩, step83079⟩, step83080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17983 : Forces 13 101 8 [1,0,0,7,0,0,5,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step39871
  decide +kernel

end Pure13L101
