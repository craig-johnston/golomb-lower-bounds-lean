import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66715 : Forces 13 101 10 [1,6,8,0,0,0,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step122090 : Forces 13 101 11 [1,6,8,9,0,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step122091 : Forces 13 101 11 [1,6,8,9,10,0,0,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step194963 : Forces 13 101 12 [1,6,8,9,0,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step194964 : Forces 13 101 12 [1,6,8,9,11,10,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step283801 : Forces 13 101 13 [1,6,8,9,0,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step283802 : Forces 13 101 13 [1,6,8,9,12,10,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step283803 : Forces 13 101 13 [1,6,8,9,0,10,11,12,4,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step283804 : Forces 13 101 13 [1,6,8,9,0,10,11,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194965 : Forces 13 101 12 [1,6,8,9,0,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283802⟩, True.intro⟩, True.intro⟩, step283803⟩, True.intro⟩, step283804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194966 : Forces 13 101 12 [1,6,8,9,0,10,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194967 : Forces 13 101 12 [1,6,8,9,0,10,0,0,4,11,2,3] [] Required := by
  refine collision 2 4 8 11 17 ?_
  decide +kernel

theorem step122092 : Forces 13 101 11 [1,6,8,9,0,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194964⟩, True.intro⟩, step194965⟩, step194966⟩, True.intro⟩, step194967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194968 : Forces 13 101 12 [1,6,8,9,0,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step194969 : Forces 13 101 12 [1,6,8,9,11,0,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step283805 : Forces 13 101 13 [1,6,8,9,0,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step283806 : Forces 13 101 13 [1,6,8,9,12,11,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step366066 : Forces 13 101 14 [1,6,8,9,0,11,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step366067 : Forces 13 101 14 [1,6,8,9,13,11,10,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step366068 : Forces 13 101 14 [1,6,8,9,0,11,10,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step283807 : Forces 13 101 13 [1,6,8,9,0,11,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283808 : Forces 13 101 13 [1,6,8,9,0,11,10,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194970 : Forces 13 101 12 [1,6,8,9,0,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283806⟩, True.intro⟩, True.intro⟩, step283807⟩, True.intro⟩, step283808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194971 : Forces 13 101 12 [1,6,8,9,0,0,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194972 : Forces 13 101 12 [1,6,8,9,0,0,10,0,4,11,2,3] [] Required := by
  refine collision 2 4 8 11 17 ?_
  decide +kernel

theorem step122093 : Forces 13 101 11 [1,6,8,9,0,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194969⟩, step194970⟩, True.intro⟩, step194971⟩, True.intro⟩, step194972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122094 : Forces 13 101 11 [1,6,8,9,0,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step122095 : Forces 13 101 11 [1,6,8,9,0,0,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66716 : Forces 13 101 10 [1,6,8,9,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122091⟩, step122092⟩, step122093⟩, step122094⟩, True.intro⟩, step122095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122096 : Forces 13 101 11 [1,6,8,0,9,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step122097 : Forces 13 101 11 [1,6,8,10,9,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step194973 : Forces 13 101 12 [1,6,8,0,9,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step194974 : Forces 13 101 12 [1,6,8,11,9,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step283809 : Forces 13 101 13 [1,6,8,0,9,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step283810 : Forces 13 101 13 [1,6,8,12,9,10,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step366069 : Forces 13 101 14 [1,6,8,0,9,10,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366070 : Forces 13 101 14 [1,6,8,13,9,10,11,12,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366071 : Forces 13 101 14 [1,6,8,0,9,10,11,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step283811 : Forces 13 101 13 [1,6,8,0,9,10,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283812 : Forces 13 101 13 [1,6,8,0,9,10,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194975 : Forces 13 101 12 [1,6,8,0,9,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283811⟩, True.intro⟩, step283812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194976 : Forces 13 101 12 [1,6,8,0,9,10,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194977 : Forces 13 101 12 [1,6,8,0,9,10,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122098 : Forces 13 101 11 [1,6,8,0,9,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194974⟩, True.intro⟩, True.intro⟩, step194975⟩, step194976⟩, True.intro⟩, step194977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194978 : Forces 13 101 12 [1,6,8,0,9,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step283813 : Forces 13 101 13 [1,6,8,11,9,0,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366072 : Forces 13 101 14 [1,6,8,11,9,12,10,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366073 : Forces 13 101 14 [1,6,8,11,9,12,10,13,4,0,2,3] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step366074 : Forces 13 101 14 [1,6,8,11,9,12,10,0,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step283814 : Forces 13 101 13 [1,6,8,11,9,12,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366073⟩, True.intro⟩, step366074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283815 : Forces 13 101 13 [1,6,8,11,9,0,10,12,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step283816 : Forces 13 101 13 [1,6,8,11,9,0,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194979 : Forces 13 101 12 [1,6,8,11,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283814⟩, True.intro⟩, step283815⟩, True.intro⟩, step283816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283817 : Forces 13 101 13 [1,6,8,0,9,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step283818 : Forces 13 101 13 [1,6,8,12,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step366075 : Forces 13 101 14 [1,6,8,0,9,11,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366076 : Forces 13 101 14 [1,6,8,13,9,11,10,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step366077 : Forces 13 101 14 [1,6,8,0,9,11,10,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step283819 : Forces 13 101 13 [1,6,8,0,9,11,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283820 : Forces 13 101 13 [1,6,8,0,9,11,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194980 : Forces 13 101 12 [1,6,8,0,9,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283819⟩, True.intro⟩, step283820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194981 : Forces 13 101 12 [1,6,8,0,9,0,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194982 : Forces 13 101 12 [1,6,8,0,9,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122099 : Forces 13 101 11 [1,6,8,0,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194979⟩, True.intro⟩, step194980⟩, True.intro⟩, step194981⟩, True.intro⟩, step194982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122100 : Forces 13 101 11 [1,6,8,0,9,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step122101 : Forces 13 101 11 [1,6,8,0,9,0,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66717 : Forces 13 101 10 [1,6,8,0,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122097⟩, True.intro⟩, step122098⟩, step122099⟩, step122100⟩, True.intro⟩, step122101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122102 : Forces 13 101 11 [1,6,8,0,0,9,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step194983 : Forces 13 101 12 [1,6,8,10,0,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step283821 : Forces 13 101 13 [1,6,8,10,11,9,0,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step283822 : Forces 13 101 13 [1,6,8,10,11,9,12,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step366078 : Forces 13 101 14 [1,6,8,10,11,9,0,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366079 : Forces 13 101 14 [1,6,8,10,11,9,13,12,4,0,2,3] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step366080 : Forces 13 101 14 [1,6,8,10,11,9,0,12,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283823 : Forces 13 101 13 [1,6,8,10,11,9,0,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366079⟩, True.intro⟩, True.intro⟩, step366080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283824 : Forces 13 101 13 [1,6,8,10,11,9,0,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194984 : Forces 13 101 12 [1,6,8,10,11,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283822⟩, step283823⟩, True.intro⟩, step283824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283825 : Forces 13 101 13 [1,6,8,10,0,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step366081 : Forces 13 101 14 [1,6,8,10,12,9,11,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366082 : Forces 13 101 14 [1,6,8,10,12,9,11,13,4,0,2,3] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step366083 : Forces 13 101 14 [1,6,8,10,12,9,11,0,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283826 : Forces 13 101 13 [1,6,8,10,12,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366082⟩, True.intro⟩, step366083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366084 : Forces 13 101 14 [1,6,8,10,0,9,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step366085 : Forces 13 101 14 [1,6,8,10,13,9,11,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step366086 : Forces 13 101 14 [1,6,8,10,0,9,11,12,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283827 : Forces 13 101 13 [1,6,8,10,0,9,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283828 : Forces 13 101 13 [1,6,8,10,0,9,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194985 : Forces 13 101 12 [1,6,8,10,0,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283826⟩, True.intro⟩, True.intro⟩, step283827⟩, True.intro⟩, step283828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194986 : Forces 13 101 12 [1,6,8,10,0,9,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194987 : Forces 13 101 12 [1,6,8,10,0,9,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122103 : Forces 13 101 11 [1,6,8,10,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194984⟩, True.intro⟩, step194985⟩, step194986⟩, True.intro⟩, step194987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194988 : Forces 13 101 12 [1,6,8,0,10,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step194989 : Forces 13 101 12 [1,6,8,11,10,9,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step283829 : Forces 13 101 13 [1,6,8,0,10,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step283830 : Forces 13 101 13 [1,6,8,12,10,9,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step366087 : Forces 13 101 14 [1,6,8,0,10,9,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366088 : Forces 13 101 14 [1,6,8,13,10,9,11,12,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366089 : Forces 13 101 14 [1,6,8,0,10,9,11,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step283831 : Forces 13 101 13 [1,6,8,0,10,9,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283832 : Forces 13 101 13 [1,6,8,0,10,9,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194990 : Forces 13 101 12 [1,6,8,0,10,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283831⟩, True.intro⟩, step283832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194991 : Forces 13 101 12 [1,6,8,0,10,9,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194992 : Forces 13 101 12 [1,6,8,0,10,9,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122104 : Forces 13 101 11 [1,6,8,0,10,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194989⟩, True.intro⟩, True.intro⟩, step194990⟩, step194991⟩, True.intro⟩, step194992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194993 : Forces 13 101 12 [1,6,8,0,0,9,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step194994 : Forces 13 101 12 [1,6,8,11,0,9,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step283833 : Forces 13 101 13 [1,6,8,0,11,9,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step283834 : Forces 13 101 13 [1,6,8,12,11,9,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step366090 : Forces 13 101 14 [1,6,8,0,11,9,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449595 : Forces 13 101 18 [1,6,8,13,11,9,10,12,4,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449596 : Forces 13 101 18 [1,6,8,13,11,9,10,12,4,17,2,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step445809 : Forces 13 101 17 [1,6,8,13,11,9,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step449595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436091 : Forces 13 101 16 [1,6,8,13,11,9,10,12,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step445809
  decide +kernel

theorem step412732 : Forces 13 101 15 [1,6,8,13,11,9,10,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step436091
  decide +kernel

theorem step366091 : Forces 13 101 14 [1,6,8,13,11,9,10,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step412732
  decide +kernel

theorem step366092 : Forces 13 101 14 [1,6,8,0,11,9,10,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step283835 : Forces 13 101 13 [1,6,8,0,11,9,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283836 : Forces 13 101 13 [1,6,8,0,11,9,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194995 : Forces 13 101 12 [1,6,8,0,11,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283835⟩, True.intro⟩, step283836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194996 : Forces 13 101 12 [1,6,8,0,0,9,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194997 : Forces 13 101 12 [1,6,8,0,0,9,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122105 : Forces 13 101 11 [1,6,8,0,0,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194994⟩, step194995⟩, True.intro⟩, True.intro⟩, step194996⟩, True.intro⟩, step194997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122106 : Forces 13 101 11 [1,6,8,0,0,9,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step122107 : Forces 13 101 11 [1,6,8,0,0,9,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66718 : Forces 13 101 10 [1,6,8,0,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122103⟩, step122104⟩, True.intro⟩, step122105⟩, step122106⟩, True.intro⟩, step122107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122108 : Forces 13 101 11 [1,6,8,0,0,0,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step194998 : Forces 13 101 12 [1,6,8,10,0,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step283837 : Forces 13 101 13 [1,6,8,10,11,0,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step283838 : Forces 13 101 13 [1,6,8,10,11,12,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step283839 : Forces 13 101 13 [1,6,8,10,11,0,9,12,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step283840 : Forces 13 101 13 [1,6,8,10,11,0,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step194999 : Forces 13 101 12 [1,6,8,10,11,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283838⟩, True.intro⟩, step283839⟩, True.intro⟩, step283840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283841 : Forces 13 101 13 [1,6,8,10,0,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step366093 : Forces 13 101 14 [1,6,8,10,12,11,9,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366094 : Forces 13 101 14 [1,6,8,10,12,11,9,13,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step366095 : Forces 13 101 14 [1,6,8,10,12,11,9,0,4,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283842 : Forces 13 101 13 [1,6,8,10,12,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366094⟩, True.intro⟩, step366095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283843 : Forces 13 101 13 [1,6,8,10,0,11,9,12,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step283844 : Forces 13 101 13 [1,6,8,10,0,11,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195000 : Forces 13 101 12 [1,6,8,10,0,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283842⟩, True.intro⟩, True.intro⟩, step283843⟩, True.intro⟩, step283844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195001 : Forces 13 101 12 [1,6,8,10,0,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195002 : Forces 13 101 12 [1,6,8,10,0,0,9,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122109 : Forces 13 101 11 [1,6,8,10,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step194998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194999⟩, step195000⟩, True.intro⟩, step195001⟩, True.intro⟩, step195002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195003 : Forces 13 101 12 [1,6,8,0,10,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step283845 : Forces 13 101 13 [1,6,8,11,10,0,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step283846 : Forces 13 101 13 [1,6,8,11,10,12,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step283847 : Forces 13 101 13 [1,6,8,11,10,0,9,12,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step283848 : Forces 13 101 13 [1,6,8,11,10,0,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195004 : Forces 13 101 12 [1,6,8,11,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283846⟩, True.intro⟩, step283847⟩, True.intro⟩, step283848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283849 : Forces 13 101 13 [1,6,8,0,10,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step283850 : Forces 13 101 13 [1,6,8,12,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step283851 : Forces 13 101 13 [1,6,8,0,10,11,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283852 : Forces 13 101 13 [1,6,8,0,10,11,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195005 : Forces 13 101 12 [1,6,8,0,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283851⟩, True.intro⟩, step283852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195006 : Forces 13 101 12 [1,6,8,0,10,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195007 : Forces 13 101 12 [1,6,8,0,10,0,9,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122110 : Forces 13 101 11 [1,6,8,0,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195004⟩, True.intro⟩, step195005⟩, True.intro⟩, step195006⟩, True.intro⟩, step195007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195008 : Forces 13 101 12 [1,6,8,0,0,10,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step195009 : Forces 13 101 12 [1,6,8,11,0,10,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step283853 : Forces 13 101 13 [1,6,8,0,11,10,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step366096 : Forces 13 101 14 [1,6,8,12,11,10,9,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366097 : Forces 13 101 14 [1,6,8,12,11,10,9,13,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step366098 : Forces 13 101 14 [1,6,8,12,11,10,9,0,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step283854 : Forces 13 101 13 [1,6,8,12,11,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366097⟩, True.intro⟩, step366098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283855 : Forces 13 101 13 [1,6,8,0,11,10,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283856 : Forces 13 101 13 [1,6,8,0,11,10,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195010 : Forces 13 101 12 [1,6,8,0,11,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step283853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283855⟩, True.intro⟩, step283856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195011 : Forces 13 101 12 [1,6,8,0,0,10,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195012 : Forces 13 101 12 [1,6,8,0,0,10,9,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122111 : Forces 13 101 11 [1,6,8,0,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195009⟩, step195010⟩, True.intro⟩, True.intro⟩, step195011⟩, True.intro⟩, step195012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122112 : Forces 13 101 11 [1,6,8,0,0,0,9,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step122113 : Forces 13 101 11 [1,6,8,0,0,0,9,0,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66719 : Forces 13 101 10 [1,6,8,0,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122109⟩, step122110⟩, step122111⟩, True.intro⟩, step122112⟩, True.intro⟩, step122113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122114 : Forces 13 101 11 [1,6,8,0,0,0,0,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step122115 : Forces 13 101 11 [1,6,8,10,0,0,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step195013 : Forces 13 101 12 [1,6,8,0,10,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step195014 : Forces 13 101 12 [1,6,8,11,10,0,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step283857 : Forces 13 101 13 [1,6,8,0,10,11,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283858 : Forces 13 101 13 [1,6,8,12,10,11,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992730839439c8),(741,p 0x64c52462904c939839ca),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step283859 : Forces 13 101 13 [1,6,8,0,10,11,12,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283860 : Forces 13 101 13 [1,6,8,0,10,11,0,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195015 : Forces 13 101 12 [1,6,8,0,10,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283858⟩, True.intro⟩, True.intro⟩, step283859⟩, True.intro⟩, True.intro⟩, step283860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283861 : Forces 13 101 13 [1,6,8,0,10,0,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step283862 : Forces 13 101 13 [1,6,8,12,10,0,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step445810 : Forces 13 101 17 [1,6,8,0,10,12,11,9,4,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445811 : Forces 13 101 17 [1,6,8,16,10,12,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step445812 : Forces 13 101 17 [1,6,8,0,10,12,11,9,4,16,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step436092 : Forces 13 101 16 [1,6,8,0,10,12,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step445810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412733 : Forces 13 101 15 [1,6,8,0,10,12,11,9,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step436092
  decide +kernel

theorem step366099 : Forces 13 101 14 [1,6,8,0,10,12,11,9,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step412733
  decide +kernel

theorem step283863 : Forces 13 101 13 [1,6,8,0,10,12,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366099
  decide +kernel

theorem step283864 : Forces 13 101 13 [1,6,8,0,10,0,11,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195016 : Forces 13 101 12 [1,6,8,0,10,0,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283862⟩, True.intro⟩, step283863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195017 : Forces 13 101 12 [1,6,8,0,10,0,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122116 : Forces 13 101 11 [1,6,8,0,10,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195014⟩, True.intro⟩, step195015⟩, step195016⟩, True.intro⟩, True.intro⟩, step195017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195018 : Forces 13 101 12 [1,6,8,0,0,10,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step195019 : Forces 13 101 12 [1,6,8,11,0,10,0,9,4,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xc98a48c520992730f18a40a51852882942),(666,p 0xc98a4931ce61a2948),(2667,p 0x739c294a)] ?_
  decide +kernel

theorem step283865 : Forces 13 101 13 [1,6,8,0,11,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283866 : Forces 13 101 13 [1,6,8,12,11,10,0,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step283867 : Forces 13 101 13 [1,6,8,0,11,10,12,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step283868 : Forces 13 101 13 [1,6,8,0,11,10,0,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195020 : Forces 13 101 12 [1,6,8,0,11,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283866⟩, True.intro⟩, True.intro⟩, step283867⟩, True.intro⟩, True.intro⟩, step283868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283869 : Forces 13 101 13 [1,6,8,0,0,10,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step283870 : Forces 13 101 13 [1,6,8,12,0,10,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step445813 : Forces 13 101 17 [1,6,8,0,12,10,11,9,4,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445814 : Forces 13 101 17 [1,6,8,16,12,10,11,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step445815 : Forces 13 101 17 [1,6,8,0,12,10,11,9,4,16,2,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step436093 : Forces 13 101 16 [1,6,8,0,12,10,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step445813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412734 : Forces 13 101 15 [1,6,8,0,12,10,11,9,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step436093
  decide +kernel

theorem step366100 : Forces 13 101 14 [1,6,8,0,12,10,11,9,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step412734
  decide +kernel

theorem step283871 : Forces 13 101 13 [1,6,8,0,12,10,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366100
  decide +kernel

theorem step283872 : Forces 13 101 13 [1,6,8,0,0,10,11,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195021 : Forces 13 101 12 [1,6,8,0,0,10,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283870⟩, step283871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195022 : Forces 13 101 12 [1,6,8,0,0,10,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122117 : Forces 13 101 11 [1,6,8,0,0,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195019⟩, step195020⟩, True.intro⟩, step195021⟩, True.intro⟩, True.intro⟩, step195022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195023 : Forces 13 101 12 [1,6,8,0,0,0,10,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step195024 : Forces 13 101 12 [1,6,8,11,0,0,10,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step283873 : Forces 13 101 13 [1,6,8,0,11,0,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step283874 : Forces 13 101 13 [1,6,8,12,11,0,10,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step283875 : Forces 13 101 13 [1,6,8,0,11,12,10,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step283876 : Forces 13 101 13 [1,6,8,0,11,0,10,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195025 : Forces 13 101 12 [1,6,8,0,11,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step283873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283874⟩, True.intro⟩, step283875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195026 : Forces 13 101 12 [1,6,8,0,0,11,10,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231481e58a41842082102),(3,p 0x162108)] ?_
  decide +kernel

theorem step195027 : Forces 13 101 12 [1,6,8,0,0,0,10,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122118 : Forces 13 101 11 [1,6,8,0,0,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195024⟩, step195025⟩, step195026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122119 : Forces 13 101 11 [1,6,8,0,0,0,0,9,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66720 : Forces 13 101 10 [1,6,8,0,0,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122115⟩, step122116⟩, step122117⟩, step122118⟩, True.intro⟩, True.intro⟩, step122119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66721 : Forces 13 101 10 [1,6,8,0,0,0,0,0,4,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step31516 : Forces 13 101 9 [1,6,8,0,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66716⟩, step66717⟩, step66718⟩, step66719⟩, step66720⟩, True.intro⟩, step66721⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
