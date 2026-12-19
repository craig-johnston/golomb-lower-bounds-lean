import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step135640 : Forces 13 101 11 [1,4,8,0,3,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step135641 : Forces 13 101 11 [1,4,8,10,3,0,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135642 : Forces 13 101 11 [1,4,8,0,3,10,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step212308 : Forces 13 101 12 [1,4,8,0,3,0,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212309 : Forces 13 101 12 [1,4,8,11,3,0,10,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step438704 : Forces 13 101 16 [1,4,8,0,3,11,10,0,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438705 : Forces 13 101 16 [1,4,8,15,3,11,10,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step438706 : Forces 13 101 16 [1,4,8,0,3,11,10,15,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step438707 : Forces 13 101 16 [1,4,8,0,3,11,10,0,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step418769 : Forces 13 101 15 [1,4,8,0,3,11,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step438704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438706⟩, True.intro⟩, step438707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377966 : Forces 13 101 14 [1,4,8,0,3,11,10,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step418769
  decide +kernel

theorem step304926 : Forces 13 101 13 [1,4,8,0,3,11,10,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step377966
  decide +kernel

theorem step212310 : Forces 13 101 12 [1,4,8,0,3,11,10,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step304926
  decide +kernel

theorem step418770 : Forces 13 101 15 [1,4,8,0,3,0,10,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418771 : Forces 13 101 15 [1,4,8,14,3,0,10,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step418772 : Forces 13 101 15 [1,4,8,0,3,14,10,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step418773 : Forces 13 101 15 [1,4,8,0,3,0,10,11,6,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step377967 : Forces 13 101 14 [1,4,8,0,3,0,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step418770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418771⟩, True.intro⟩, step418772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304927 : Forces 13 101 13 [1,4,8,0,3,0,10,11,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step377967
  decide +kernel

theorem step212311 : Forces 13 101 12 [1,4,8,0,3,0,10,11,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step304927
  decide +kernel

theorem step418774 : Forces 13 101 15 [1,4,8,0,3,0,10,0,6,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418775 : Forces 13 101 15 [1,4,8,14,3,0,10,0,6,11,7,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step418776 : Forces 13 101 15 [1,4,8,0,3,14,10,0,6,11,7,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step418777 : Forces 13 101 15 [1,4,8,0,3,0,10,14,6,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step377968 : Forces 13 101 14 [1,4,8,0,3,0,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step418774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418775⟩, True.intro⟩, step418776⟩, True.intro⟩, step418777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304928 : Forces 13 101 13 [1,4,8,0,3,0,10,0,6,11,7,2] [] Required := by
  refine advance 0 3 ?_ step377968
  decide +kernel

theorem step212312 : Forces 13 101 12 [1,4,8,0,3,0,10,0,6,11,7,2] [] Required := by
  refine advance 1 3 ?_ step304928
  decide +kernel

theorem step135643 : Forces 13 101 11 [1,4,8,0,3,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step212308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212309⟩, True.intro⟩, step212310⟩, True.intro⟩, step212311⟩, True.intro⟩, step212312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212313 : Forces 13 101 12 [1,4,8,0,3,0,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212314 : Forces 13 101 12 [1,4,8,11,3,0,0,10,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step212315 : Forces 13 101 12 [1,4,8,0,3,11,0,10,6,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x14a50739c2908),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step418778 : Forces 13 101 15 [1,4,8,0,3,0,11,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418779 : Forces 13 101 15 [1,4,8,14,3,0,11,10,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step438708 : Forces 13 101 16 [1,4,8,0,3,14,11,10,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438709 : Forces 13 101 16 [1,4,8,15,3,14,11,10,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step438710 : Forces 13 101 16 [1,4,8,0,3,14,11,10,6,15,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step418780 : Forces 13 101 15 [1,4,8,0,3,14,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step438708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418781 : Forces 13 101 15 [1,4,8,0,3,0,11,10,6,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step377969 : Forces 13 101 14 [1,4,8,0,3,0,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step418778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418779⟩, True.intro⟩, step418780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304929 : Forces 13 101 13 [1,4,8,0,3,0,11,10,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step377969
  decide +kernel

theorem step212316 : Forces 13 101 12 [1,4,8,0,3,0,11,10,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step304929
  decide +kernel

theorem step212317 : Forces 13 101 12 [1,4,8,0,3,0,0,10,6,11,7,2] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step135644 : Forces 13 101 11 [1,4,8,0,3,0,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step212313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212314⟩, True.intro⟩, step212315⟩, step212316⟩, True.intro⟩, True.intro⟩, step212317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135645 : Forces 13 101 11 [1,4,8,0,3,0,0,0,6,10,7,2] [] Required := by
  refine priced 9999 [(588,p 0x5533c731468a41852082902),(2353,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step75705 : Forces 13 101 10 [1,4,8,0,3,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step135640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135641⟩, True.intro⟩, step135642⟩, step135643⟩, step135644⟩, True.intro⟩, step135645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35616 : Forces 13 101 9 [1,4,8,0,3,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75705
  decide +kernel

theorem step135646 : Forces 13 101 11 [1,4,0,8,3,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step135647 : Forces 13 101 11 [1,4,10,8,3,0,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step135648 : Forces 13 101 11 [1,4,0,8,3,10,0,0,6,0,7,2] [] Required := by
  refine priced 10001 [(455,p 0x19314932992730839439c834618830c2),(454,p 0x1931492a990730739439c834518828c2),(2727,p 0x294a2239ce)] ?_
  decide +kernel

theorem step304930 : Forces 13 101 13 [1,4,0,8,3,0,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304931 : Forces 13 101 13 [1,4,12,8,3,0,10,0,6,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step377970 : Forces 13 101 14 [1,4,0,8,3,12,10,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377971 : Forces 13 101 14 [1,4,13,8,3,12,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step377972 : Forces 13 101 14 [1,4,0,8,3,12,10,13,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step377973 : Forces 13 101 14 [1,4,0,8,3,12,10,0,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step304932 : Forces 13 101 13 [1,4,0,8,3,12,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step377970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377972⟩, True.intro⟩, step377973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377974 : Forces 13 101 14 [1,4,0,8,3,0,10,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377975 : Forces 13 101 14 [1,4,13,8,3,0,10,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step418782 : Forces 13 101 15 [1,4,0,8,3,13,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418783 : Forces 13 101 15 [1,4,14,8,3,13,10,12,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418784 : Forces 13 101 15 [1,4,0,8,3,13,10,12,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step377976 : Forces 13 101 14 [1,4,0,8,3,13,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step418782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377977 : Forces 13 101 14 [1,4,0,8,3,0,10,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step304933 : Forces 13 101 13 [1,4,0,8,3,0,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step377974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377975⟩, True.intro⟩, True.intro⟩, step377976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377978 : Forces 13 101 14 [1,4,0,8,3,0,10,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377979 : Forces 13 101 14 [1,4,13,8,3,0,10,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step418785 : Forces 13 101 15 [1,4,0,8,3,13,10,0,6,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418786 : Forces 13 101 15 [1,4,14,8,3,13,10,0,6,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step418787 : Forces 13 101 15 [1,4,0,8,3,13,10,14,6,12,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step377980 : Forces 13 101 14 [1,4,0,8,3,13,10,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step418785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377981 : Forces 13 101 14 [1,4,0,8,3,0,10,13,6,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step304934 : Forces 13 101 13 [1,4,0,8,3,0,10,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step377978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377979⟩, True.intro⟩, True.intro⟩, step377980⟩, True.intro⟩, step377981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212318 : Forces 13 101 12 [1,4,0,8,3,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step304930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304931⟩, True.intro⟩, True.intro⟩, step304932⟩, True.intro⟩, step304933⟩, True.intro⟩, step304934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135649 : Forces 13 101 11 [1,4,0,8,3,0,10,0,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step212318
  decide +kernel

theorem step304935 : Forces 13 101 13 [1,4,0,8,3,0,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step304936 : Forces 13 101 13 [1,4,12,8,3,0,0,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step377982 : Forces 13 101 14 [1,4,0,8,3,12,0,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step377983 : Forces 13 101 14 [1,4,13,8,3,12,0,10,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step377984 : Forces 13 101 14 [1,4,0,8,3,12,13,10,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step418788 : Forces 13 101 15 [1,4,0,8,3,12,0,10,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418789 : Forces 13 101 15 [1,4,14,8,3,12,0,10,6,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step418790 : Forces 13 101 15 [1,4,0,8,3,12,14,10,6,13,7,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step377985 : Forces 13 101 14 [1,4,0,8,3,12,0,10,6,13,7,2] [] Required := by
  refine splitGap ?_ step418788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304937 : Forces 13 101 13 [1,4,0,8,3,12,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step377982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377984⟩, True.intro⟩, True.intro⟩, step377985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377986 : Forces 13 101 14 [1,4,0,8,3,0,12,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377987 : Forces 13 101 14 [1,4,13,8,3,0,12,10,6,0,7,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step377988 : Forces 13 101 14 [1,4,0,8,3,13,12,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step377989 : Forces 13 101 14 [1,4,0,8,3,0,12,10,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step304938 : Forces 13 101 13 [1,4,0,8,3,0,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step377986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377987⟩, True.intro⟩, True.intro⟩, step377988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377990 : Forces 13 101 14 [1,4,0,8,3,0,0,10,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step377991 : Forces 13 101 14 [1,4,13,8,3,0,0,10,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step377992 : Forces 13 101 14 [1,4,0,8,3,13,0,10,6,12,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step377993 : Forces 13 101 14 [1,4,0,8,3,0,13,10,6,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step304939 : Forces 13 101 13 [1,4,0,8,3,0,0,10,6,12,7,2] [] Required := by
  refine splitGap ?_ step377990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377991⟩, True.intro⟩, True.intro⟩, step377992⟩, step377993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212319 : Forces 13 101 12 [1,4,0,8,3,0,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step304935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304936⟩, True.intro⟩, True.intro⟩, step304937⟩, step304938⟩, True.intro⟩, True.intro⟩, step304939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135650 : Forces 13 101 11 [1,4,0,8,3,0,0,10,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step212319
  decide +kernel

theorem step304940 : Forces 13 101 13 [1,4,0,8,3,0,0,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step304941 : Forces 13 101 13 [1,4,12,8,3,0,0,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304942 : Forces 13 101 13 [1,4,0,8,3,12,0,0,6,10,7,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step377994 : Forces 13 101 14 [1,4,0,8,3,0,12,0,6,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377995 : Forces 13 101 14 [1,4,13,8,3,0,12,0,6,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377996 : Forces 13 101 14 [1,4,0,8,3,13,12,0,6,10,7,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step377997 : Forces 13 101 14 [1,4,0,8,3,0,12,13,6,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step304943 : Forces 13 101 13 [1,4,0,8,3,0,12,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step377994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377995⟩, True.intro⟩, True.intro⟩, step377996⟩, True.intro⟩, step377997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304944 : Forces 13 101 13 [1,4,0,8,3,0,0,12,6,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step212320 : Forces 13 101 12 [1,4,0,8,3,0,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step304940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304941⟩, True.intro⟩, True.intro⟩, step304942⟩, step304943⟩, step304944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135651 : Forces 13 101 11 [1,4,0,8,3,0,0,0,6,10,7,2] [] Required := by
  refine advance 3 5 ?_ step212320
  decide +kernel

theorem step75706 : Forces 13 101 10 [1,4,0,8,3,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step135646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135647⟩, True.intro⟩, True.intro⟩, step135648⟩, step135649⟩, step135650⟩, True.intro⟩, step135651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35617 : Forces 13 101 9 [1,4,0,8,3,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75706
  decide +kernel

theorem step135652 : Forces 13 101 11 [1,4,0,0,3,8,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step304945 : Forces 13 101 13 [1,4,10,0,3,8,0,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step304946 : Forces 13 101 13 [1,4,10,12,3,8,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step377998 : Forces 13 101 14 [1,4,10,0,3,8,12,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step377999 : Forces 13 101 14 [1,4,10,13,3,8,12,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step446776 : Forces 13 101 17 [1,4,10,0,3,8,12,13,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446777 : Forces 13 101 17 [1,4,10,16,3,8,12,13,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446778 : Forces 13 101 17 [1,4,10,0,3,8,12,13,6,16,7,2] [] Required := by
  refine collision 6 8 9 12 25 ?_
  decide +kernel

theorem step438711 : Forces 13 101 16 [1,4,10,0,3,8,12,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step446776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418791 : Forces 13 101 15 [1,4,10,0,3,8,12,13,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step438711
  decide +kernel

theorem step378000 : Forces 13 101 14 [1,4,10,0,3,8,12,13,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step418791
  decide +kernel

theorem step378001 : Forces 13 101 14 [1,4,10,0,3,8,12,0,6,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step304947 : Forces 13 101 13 [1,4,10,0,3,8,12,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step377998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378000⟩, True.intro⟩, step378001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378002 : Forces 13 101 14 [1,4,10,0,3,8,0,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378003 : Forces 13 101 14 [1,4,10,13,3,8,0,12,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446779 : Forces 13 101 17 [1,4,10,0,3,8,13,12,6,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446780 : Forces 13 101 17 [1,4,10,16,3,8,13,12,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step446781 : Forces 13 101 17 [1,4,10,0,3,8,13,12,6,16,7,2] [] Required := by
  refine collision 6 8 9 12 25 ?_
  decide +kernel

theorem step438712 : Forces 13 101 16 [1,4,10,0,3,8,13,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step446779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418792 : Forces 13 101 15 [1,4,10,0,3,8,13,12,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step438712
  decide +kernel

theorem step378004 : Forces 13 101 14 [1,4,10,0,3,8,13,12,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step418792
  decide +kernel

theorem step446782 : Forces 13 101 17 [1,4,10,0,3,8,0,12,6,13,7,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446783 : Forces 13 101 17 [1,4,10,16,3,8,0,12,6,13,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step446784 : Forces 13 101 17 [1,4,10,0,3,8,16,12,6,13,7,2] [] Required := by
  refine collision 6 8 8 12 28 ?_
  decide +kernel

theorem step438713 : Forces 13 101 16 [1,4,10,0,3,8,0,12,6,13,7,2] [] Required := by
  refine splitGap ?_ step446782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446783⟩, True.intro⟩, True.intro⟩, step446784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418793 : Forces 13 101 15 [1,4,10,0,3,8,0,12,6,13,7,2] [] Required := by
  refine advance 0 3 ?_ step438713
  decide +kernel

theorem step378005 : Forces 13 101 14 [1,4,10,0,3,8,0,12,6,13,7,2] [] Required := by
  refine advance 1 3 ?_ step418793
  decide +kernel

theorem step304948 : Forces 13 101 13 [1,4,10,0,3,8,0,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step378002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378003⟩, True.intro⟩, True.intro⟩, step378004⟩, True.intro⟩, True.intro⟩, step378005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378006 : Forces 13 101 14 [1,4,10,0,3,8,0,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step378007 : Forces 13 101 14 [1,4,10,13,3,8,0,0,6,12,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step378008 : Forces 13 101 14 [1,4,10,0,3,8,13,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step378009 : Forces 13 101 14 [1,4,10,0,3,8,0,13,6,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step304949 : Forces 13 101 13 [1,4,10,0,3,8,0,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step378006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378007⟩, True.intro⟩, True.intro⟩, step378008⟩, step378009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212321 : Forces 13 101 12 [1,4,10,0,3,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step304945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304946⟩, True.intro⟩, True.intro⟩, step304947⟩, step304948⟩, True.intro⟩, step304949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135653 : Forces 13 101 11 [1,4,10,0,3,8,0,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212321
  decide +kernel

theorem step304950 : Forces 13 101 13 [1,4,0,10,3,8,0,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step304951 : Forces 13 101 13 [1,4,12,10,3,8,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step418794 : Forces 13 101 15 [1,4,0,10,3,8,12,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step418795 : Forces 13 101 15 [1,4,14,10,3,8,12,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step418796 : Forces 13 101 15 [1,4,0,10,3,8,12,14,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step418797 : Forces 13 101 15 [1,4,0,10,3,8,12,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step378010 : Forces 13 101 14 [1,4,0,10,3,8,12,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step418794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418796⟩, True.intro⟩, step418797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304952 : Forces 13 101 13 [1,4,0,10,3,8,12,0,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step378010
  decide +kernel

theorem step304953 : Forces 13 101 13 [1,4,0,10,3,8,0,12,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step304954 : Forces 13 101 13 [1,4,0,10,3,8,0,0,6,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step212322 : Forces 13 101 12 [1,4,0,10,3,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step304950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304952⟩, step304953⟩, True.intro⟩, step304954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135654 : Forces 13 101 11 [1,4,0,10,3,8,0,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212322
  decide +kernel

theorem step304955 : Forces 13 101 13 [1,4,0,0,3,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step378011 : Forces 13 101 14 [1,4,12,0,3,8,10,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378012 : Forces 13 101 14 [1,4,12,13,3,8,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step418798 : Forces 13 101 15 [1,4,12,0,3,8,10,13,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418799 : Forces 13 101 15 [1,4,12,14,3,8,10,13,6,0,7,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step418800 : Forces 13 101 15 [1,4,12,0,3,8,10,13,6,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step378013 : Forces 13 101 14 [1,4,12,0,3,8,10,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step418798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418801 : Forces 13 101 15 [1,4,12,0,3,8,10,0,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step418802 : Forces 13 101 15 [1,4,12,14,3,8,10,0,6,13,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step418803 : Forces 13 101 15 [1,4,12,0,3,8,10,14,6,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step378014 : Forces 13 101 14 [1,4,12,0,3,8,10,0,6,13,7,2] [] Required := by
  refine splitGap ?_ step418801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304956 : Forces 13 101 13 [1,4,12,0,3,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step378011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378013⟩, True.intro⟩, step378014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378015 : Forces 13 101 14 [1,4,0,12,3,8,10,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378016 : Forces 13 101 14 [1,4,13,12,3,8,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step378017 : Forces 13 101 14 [1,4,0,12,3,8,10,13,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step418804 : Forces 13 101 15 [1,4,0,12,3,8,10,0,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418805 : Forces 13 101 15 [1,4,14,12,3,8,10,0,6,13,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step418806 : Forces 13 101 15 [1,4,0,12,3,8,10,14,6,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step378018 : Forces 13 101 14 [1,4,0,12,3,8,10,0,6,13,7,2] [] Required := by
  refine splitGap ?_ step418804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304957 : Forces 13 101 13 [1,4,0,12,3,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step378015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378017⟩, True.intro⟩, step378018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304958 : Forces 13 101 13 [1,4,0,0,3,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step304959 : Forces 13 101 13 [1,4,0,0,3,8,10,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step212323 : Forces 13 101 12 [1,4,0,0,3,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step304955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304956⟩, step304957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304958⟩, True.intro⟩, step304959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135655 : Forces 13 101 11 [1,4,0,0,3,8,10,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212323
  decide +kernel

theorem step304960 : Forces 13 101 13 [1,4,0,0,3,8,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step304961 : Forces 13 101 13 [1,4,12,0,3,8,0,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step378019 : Forces 13 101 14 [1,4,0,12,3,8,0,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378020 : Forces 13 101 14 [1,4,13,12,3,8,0,10,6,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step378021 : Forces 13 101 14 [1,4,0,12,3,8,13,10,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step418807 : Forces 13 101 15 [1,4,0,12,3,8,0,10,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418808 : Forces 13 101 15 [1,4,14,12,3,8,0,10,6,13,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step418809 : Forces 13 101 15 [1,4,0,12,3,8,14,10,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step378022 : Forces 13 101 14 [1,4,0,12,3,8,0,10,6,13,7,2] [] Required := by
  refine splitGap ?_ step418807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304962 : Forces 13 101 13 [1,4,0,12,3,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step378019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378021⟩, True.intro⟩, True.intro⟩, step378022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378023 : Forces 13 101 14 [1,4,0,0,3,8,12,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step418810 : Forces 13 101 15 [1,4,13,0,3,8,12,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418811 : Forces 13 101 15 [1,4,13,14,3,8,12,10,6,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step418812 : Forces 13 101 15 [1,4,13,0,3,8,12,10,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step378024 : Forces 13 101 14 [1,4,13,0,3,8,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step418810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378025 : Forces 13 101 14 [1,4,0,13,3,8,12,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step378026 : Forces 13 101 14 [1,4,0,0,3,8,12,10,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step304963 : Forces 13 101 13 [1,4,0,0,3,8,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step378023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378024⟩, step378025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378027 : Forces 13 101 14 [1,4,0,0,3,8,0,10,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378028 : Forces 13 101 14 [1,4,13,0,3,8,0,10,6,12,7,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step378029 : Forces 13 101 14 [1,4,0,13,3,8,0,10,6,12,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step378030 : Forces 13 101 14 [1,4,0,0,3,8,13,10,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step304964 : Forces 13 101 13 [1,4,0,0,3,8,0,10,6,12,7,2] [] Required := by
  refine splitGap ?_ step378027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378028⟩, step378029⟩, True.intro⟩, True.intro⟩, step378030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212324 : Forces 13 101 12 [1,4,0,0,3,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step304960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304961⟩, step304962⟩, True.intro⟩, True.intro⟩, step304963⟩, True.intro⟩, True.intro⟩, step304964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135656 : Forces 13 101 11 [1,4,0,0,3,8,0,10,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212324
  decide +kernel

theorem step304965 : Forces 13 101 13 [1,4,0,0,3,8,0,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step304966 : Forces 13 101 13 [1,4,12,0,3,8,0,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304967 : Forces 13 101 13 [1,4,0,12,3,8,0,0,6,10,7,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step304968 : Forces 13 101 13 [1,4,0,0,3,8,12,0,6,10,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step378031 : Forces 13 101 14 [1,4,0,0,3,8,0,12,6,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378032 : Forces 13 101 14 [1,4,13,0,3,8,0,12,6,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378033 : Forces 13 101 14 [1,4,0,13,3,8,0,12,6,10,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step378034 : Forces 13 101 14 [1,4,0,0,3,8,13,12,6,10,7,2] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step304969 : Forces 13 101 13 [1,4,0,0,3,8,0,12,6,10,7,2] [] Required := by
  refine splitGap ?_ step378031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378032⟩, step378033⟩, True.intro⟩, True.intro⟩, step378034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212325 : Forces 13 101 12 [1,4,0,0,3,8,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step304965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304966⟩, step304967⟩, True.intro⟩, True.intro⟩, step304968⟩, step304969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135657 : Forces 13 101 11 [1,4,0,0,3,8,0,0,6,10,7,2] [] Required := by
  refine advance 4 6 ?_ step212325
  decide +kernel

theorem step75707 : Forces 13 101 10 [1,4,0,0,3,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step135652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135653⟩, step135654⟩, True.intro⟩, True.intro⟩, step135655⟩, step135656⟩, True.intro⟩, step135657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35618 : Forces 13 101 9 [1,4,0,0,3,8,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75707
  decide +kernel

theorem step135658 : Forces 13 101 11 [1,4,0,0,3,0,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212326 : Forces 13 101 12 [1,4,10,0,3,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212327 : Forces 13 101 12 [1,4,10,11,3,0,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212328 : Forces 13 101 12 [1,4,10,0,3,11,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step304970 : Forces 13 101 13 [1,4,10,0,3,0,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step304971 : Forces 13 101 13 [1,4,10,12,3,0,8,11,6,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304972 : Forces 13 101 13 [1,4,10,0,3,12,8,11,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step304973 : Forces 13 101 13 [1,4,10,0,3,0,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step212329 : Forces 13 101 12 [1,4,10,0,3,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step304970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304971⟩, True.intro⟩, step304972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304974 : Forces 13 101 13 [1,4,10,0,3,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step304975 : Forces 13 101 13 [1,4,10,12,3,0,8,0,6,11,7,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step304976 : Forces 13 101 13 [1,4,10,0,3,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step304977 : Forces 13 101 13 [1,4,10,0,3,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212330 : Forces 13 101 12 [1,4,10,0,3,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step304974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304975⟩, True.intro⟩, step304976⟩, True.intro⟩, step304977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135659 : Forces 13 101 11 [1,4,10,0,3,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step212326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212327⟩, True.intro⟩, step212328⟩, True.intro⟩, step212329⟩, True.intro⟩, step212330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212331 : Forces 13 101 12 [1,4,0,10,3,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212332 : Forces 13 101 12 [1,4,11,10,3,0,8,0,6,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step304978 : Forces 13 101 13 [1,4,0,10,3,11,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304979 : Forces 13 101 13 [1,4,12,10,3,11,8,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step304980 : Forces 13 101 13 [1,4,0,10,3,11,8,12,6,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step304981 : Forces 13 101 13 [1,4,0,10,3,11,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step212333 : Forces 13 101 12 [1,4,0,10,3,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step304978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304980⟩, True.intro⟩, step304981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304982 : Forces 13 101 13 [1,4,0,10,3,0,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304983 : Forces 13 101 13 [1,4,12,10,3,0,8,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step304984 : Forces 13 101 13 [1,4,0,10,3,12,8,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304985 : Forces 13 101 13 [1,4,0,10,3,0,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step212334 : Forces 13 101 12 [1,4,0,10,3,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step304982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304983⟩, True.intro⟩, True.intro⟩, step304984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304986 : Forces 13 101 13 [1,4,0,10,3,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304987 : Forces 13 101 13 [1,4,12,10,3,0,8,0,6,11,7,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step304988 : Forces 13 101 13 [1,4,0,10,3,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step304989 : Forces 13 101 13 [1,4,0,10,3,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212335 : Forces 13 101 12 [1,4,0,10,3,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step304986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304987⟩, True.intro⟩, True.intro⟩, step304988⟩, True.intro⟩, step304989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135660 : Forces 13 101 11 [1,4,0,10,3,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step212331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212332⟩, True.intro⟩, True.intro⟩, step212333⟩, True.intro⟩, step212334⟩, True.intro⟩, step212335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212336 : Forces 13 101 12 [1,4,0,0,3,10,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step304990 : Forces 13 101 13 [1,4,11,0,3,10,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step304991 : Forces 13 101 13 [1,4,11,12,3,10,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step304992 : Forces 13 101 13 [1,4,11,0,3,10,8,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step304993 : Forces 13 101 13 [1,4,11,0,3,10,8,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step212337 : Forces 13 101 12 [1,4,11,0,3,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step304990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304992⟩, True.intro⟩, step304993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304994 : Forces 13 101 13 [1,4,0,11,3,10,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304995 : Forces 13 101 13 [1,4,12,11,3,10,8,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step304996 : Forces 13 101 13 [1,4,0,11,3,10,8,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step304997 : Forces 13 101 13 [1,4,0,11,3,10,8,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step212338 : Forces 13 101 12 [1,4,0,11,3,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step304994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304996⟩, True.intro⟩, step304997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304998 : Forces 13 101 13 [1,4,0,0,3,10,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step304999 : Forces 13 101 13 [1,4,12,0,3,10,8,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step305000 : Forces 13 101 13 [1,4,0,12,3,10,8,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step305001 : Forces 13 101 13 [1,4,0,0,3,10,8,11,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step212339 : Forces 13 101 12 [1,4,0,0,3,10,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step304998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304999⟩, step305000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212340 : Forces 13 101 12 [1,4,0,0,3,10,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step135661 : Forces 13 101 11 [1,4,0,0,3,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step212336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212337⟩, step212338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212339⟩, True.intro⟩, step212340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212341 : Forces 13 101 12 [1,4,0,0,3,0,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212342 : Forces 13 101 12 [1,4,11,0,3,0,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step305002 : Forces 13 101 13 [1,4,0,11,3,0,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305003 : Forces 13 101 13 [1,4,12,11,3,0,8,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305004 : Forces 13 101 13 [1,4,0,11,3,12,8,10,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step305005 : Forces 13 101 13 [1,4,0,11,3,0,8,10,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212343 : Forces 13 101 12 [1,4,0,11,3,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step305002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305003⟩, True.intro⟩, True.intro⟩, step305004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305006 : Forces 13 101 13 [1,4,0,0,3,11,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305007 : Forces 13 101 13 [1,4,12,0,3,11,8,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305008 : Forces 13 101 13 [1,4,0,12,3,11,8,10,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step305009 : Forces 13 101 13 [1,4,0,0,3,11,8,10,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step212344 : Forces 13 101 12 [1,4,0,0,3,11,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step305006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305007⟩, step305008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212345 : Forces 13 101 12 [1,4,0,0,3,0,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step135662 : Forces 13 101 11 [1,4,0,0,3,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step212341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212342⟩, step212343⟩, True.intro⟩, step212344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212346 : Forces 13 101 12 [1,4,0,0,3,0,8,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212347 : Forces 13 101 12 [1,4,11,0,3,0,8,0,6,10,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step305010 : Forces 13 101 13 [1,4,0,11,3,0,8,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305011 : Forces 13 101 13 [1,4,12,11,3,0,8,0,6,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step305012 : Forces 13 101 13 [1,4,0,11,3,12,8,0,6,10,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step305013 : Forces 13 101 13 [1,4,0,11,3,0,8,12,6,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step212348 : Forces 13 101 12 [1,4,0,11,3,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step305010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305011⟩, True.intro⟩, True.intro⟩, step305012⟩, True.intro⟩, step305013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212349 : Forces 13 101 12 [1,4,0,0,3,11,8,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step212350 : Forces 13 101 12 [1,4,0,0,3,0,8,11,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step135663 : Forces 13 101 11 [1,4,0,0,3,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step212346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212347⟩, step212348⟩, True.intro⟩, step212349⟩, True.intro⟩, step212350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75708 : Forces 13 101 10 [1,4,0,0,3,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step135658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135659⟩, step135660⟩, True.intro⟩, step135661⟩, True.intro⟩, step135662⟩, True.intro⟩, step135663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35619 : Forces 13 101 9 [1,4,0,0,3,0,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75708
  decide +kernel

end Pure13L101
