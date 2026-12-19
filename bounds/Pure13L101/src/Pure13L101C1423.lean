import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step83475 : Forces 13 101 10 [1,4,7,0,0,0,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step83476 : Forces 13 101 10 [1,4,7,9,0,0,0,0,3,0,6,2] [] Required := by
  refine priced 33 [(3,p 0x3262925534cf18a40a51852882942),(2,p 0xc98a4934d13452902946),(1,p 0x2679a294a)] ?_
  decide +kernel

theorem step144379 : Forces 13 101 11 [1,4,7,0,9,0,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step144380 : Forces 13 101 11 [1,4,7,10,9,0,0,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step385748 : Forces 13 101 14 [1,4,7,0,9,10,0,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step385749 : Forces 13 101 14 [1,4,7,13,9,10,0,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xc98a4954c739839ca)] ?_
  decide +kernel

theorem step423051 : Forces 13 101 15 [1,4,7,0,9,10,13,0,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423052 : Forces 13 101 15 [1,4,7,14,9,10,13,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step440598 : Forces 13 101 16 [1,4,7,0,9,10,13,14,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440599 : Forces 13 101 16 [1,4,7,15,9,10,13,14,3,0,6,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step440600 : Forces 13 101 16 [1,4,7,0,9,10,13,14,3,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step423053 : Forces 13 101 15 [1,4,7,0,9,10,13,14,3,0,6,2] [] Required := by
  refine splitGap ?_ step440598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423054 : Forces 13 101 15 [1,4,7,0,9,10,13,0,3,14,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step385750 : Forces 13 101 14 [1,4,7,0,9,10,13,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step423051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423053⟩, True.intro⟩, step423054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385751 : Forces 13 101 14 [1,4,7,0,9,10,0,13,3,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step385752 : Forces 13 101 14 [1,4,7,0,9,10,0,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step315948 : Forces 13 101 13 [1,4,7,0,9,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385749⟩, True.intro⟩, True.intro⟩, step385750⟩, step385751⟩, True.intro⟩, step385752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222575 : Forces 13 101 12 [1,4,7,0,9,10,0,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step315948
  decide +kernel

theorem step144381 : Forces 13 101 11 [1,4,7,0,9,10,0,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step222575
  decide +kernel

theorem step385753 : Forces 13 101 14 [1,4,7,0,9,0,10,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step385754 : Forces 13 101 14 [1,4,7,13,9,0,10,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xc98a49525071e318a)] ?_
  decide +kernel

theorem step423055 : Forces 13 101 15 [1,4,7,0,9,13,10,0,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423056 : Forces 13 101 15 [1,4,7,14,9,13,10,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step440601 : Forces 13 101 16 [1,4,7,0,9,13,10,14,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440602 : Forces 13 101 16 [1,4,7,15,9,13,10,14,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step440603 : Forces 13 101 16 [1,4,7,0,9,13,10,14,3,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step423057 : Forces 13 101 15 [1,4,7,0,9,13,10,14,3,0,6,2] [] Required := by
  refine splitGap ?_ step440601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423058 : Forces 13 101 15 [1,4,7,0,9,13,10,0,3,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step385755 : Forces 13 101 14 [1,4,7,0,9,13,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step423055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423057⟩, True.intro⟩, step423058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385756 : Forces 13 101 14 [1,4,7,0,9,0,10,13,3,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step385757 : Forces 13 101 14 [1,4,7,0,9,0,10,0,3,13,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e3c731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step315949 : Forces 13 101 13 [1,4,7,0,9,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385754⟩, True.intro⟩, step385755⟩, True.intro⟩, step385756⟩, True.intro⟩, step385757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222576 : Forces 13 101 12 [1,4,7,0,9,0,10,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step315949
  decide +kernel

theorem step144382 : Forces 13 101 11 [1,4,7,0,9,0,10,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step222576
  decide +kernel

theorem step144383 : Forces 13 101 11 [1,4,7,0,9,0,0,10,3,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314914a4133c631468a41852082902),(741,p 0x1729491e318c),(4815,p 0x1e318c)] ?_
  decide +kernel

theorem step144384 : Forces 13 101 11 [1,4,7,0,9,0,0,0,3,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step83477 : Forces 13 101 10 [1,4,7,0,9,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144380⟩, True.intro⟩, step144381⟩, step144382⟩, step144383⟩, True.intro⟩, step144384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144385 : Forces 13 101 11 [1,4,7,0,0,9,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step144386 : Forces 13 101 11 [1,4,7,10,0,9,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a639cc3452902946),(1666,p 0x4c739c294a),(1667,p 0x739c294a)] ?_
  decide +kernel

theorem step385758 : Forces 13 101 14 [1,4,7,0,10,9,0,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step385759 : Forces 13 101 14 [1,4,7,13,10,9,0,0,3,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c739839ca),(2857,p 0x2239ce)] ?_
  decide +kernel

theorem step423059 : Forces 13 101 15 [1,4,7,0,10,9,13,0,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440604 : Forces 13 101 16 [1,4,7,14,10,9,13,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440605 : Forces 13 101 16 [1,4,7,14,10,9,13,15,3,0,6,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step440606 : Forces 13 101 16 [1,4,7,14,10,9,13,0,3,15,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step423060 : Forces 13 101 15 [1,4,7,14,10,9,13,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440605⟩, True.intro⟩, step440606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440607 : Forces 13 101 16 [1,4,7,0,10,9,13,14,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440608 : Forces 13 101 16 [1,4,7,15,10,9,13,14,3,0,6,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step440609 : Forces 13 101 16 [1,4,7,0,10,9,13,14,3,15,6,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step423061 : Forces 13 101 15 [1,4,7,0,10,9,13,14,3,0,6,2] [] Required := by
  refine splitGap ?_ step440607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423062 : Forces 13 101 15 [1,4,7,0,10,9,13,0,3,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step385760 : Forces 13 101 14 [1,4,7,0,10,9,13,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step423059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423061⟩, True.intro⟩, step423062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385761 : Forces 13 101 14 [1,4,7,0,10,9,0,13,3,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step385762 : Forces 13 101 14 [1,4,7,0,10,9,0,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step315950 : Forces 13 101 13 [1,4,7,0,10,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385759⟩, True.intro⟩, True.intro⟩, step385760⟩, step385761⟩, True.intro⟩, step385762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222577 : Forces 13 101 12 [1,4,7,0,10,9,0,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step315950
  decide +kernel

theorem step144387 : Forces 13 101 11 [1,4,7,0,10,9,0,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step222577
  decide +kernel

theorem step385763 : Forces 13 101 14 [1,4,7,0,0,9,10,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step385764 : Forces 13 101 14 [1,4,7,13,0,9,10,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071a2948),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step423063 : Forces 13 101 15 [1,4,7,0,13,9,10,0,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423064 : Forces 13 101 15 [1,4,7,14,13,9,10,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step440610 : Forces 13 101 16 [1,4,7,0,13,9,10,14,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440611 : Forces 13 101 16 [1,4,7,15,13,9,10,14,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step440612 : Forces 13 101 16 [1,4,7,0,13,9,10,14,3,15,6,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step423065 : Forces 13 101 15 [1,4,7,0,13,9,10,14,3,0,6,2] [] Required := by
  refine splitGap ?_ step440610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423066 : Forces 13 101 15 [1,4,7,0,13,9,10,0,3,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step385765 : Forces 13 101 14 [1,4,7,0,13,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step423063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423065⟩, True.intro⟩, step423066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385766 : Forces 13 101 14 [1,4,7,0,0,9,10,13,3,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step385767 : Forces 13 101 14 [1,4,7,0,0,9,10,0,3,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step315951 : Forces 13 101 13 [1,4,7,0,0,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385764⟩, step385765⟩, True.intro⟩, True.intro⟩, step385766⟩, True.intro⟩, step385767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222578 : Forces 13 101 12 [1,4,7,0,0,9,10,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step315951
  decide +kernel

theorem step144388 : Forces 13 101 11 [1,4,7,0,0,9,10,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step222578
  decide +kernel

theorem step144389 : Forces 13 101 11 [1,4,7,0,0,9,0,10,3,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a41320e61a58a41842082102),(455,p 0x529420e7162108),(1363,p 0x52941ce7162108),(2728,p 0x1ce7162108),(454,p 0x739c294a),(1364,p 0x294a)] ?_
  decide +kernel

theorem step144390 : Forces 13 101 11 [1,4,7,0,0,9,0,0,3,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x4d11ce61a2908)] ?_
  decide +kernel

theorem step83478 : Forces 13 101 10 [1,4,7,0,0,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144386⟩, step144387⟩, True.intro⟩, step144388⟩, step144389⟩, True.intro⟩, step144390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83479 : Forces 13 101 10 [1,4,7,0,0,0,9,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79a58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a),(1667,p 0x1a294a)] ?_
  decide +kernel

theorem step83480 : Forces 13 101 10 [1,4,7,0,0,0,0,9,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83481 : Forces 13 101 10 [1,4,7,0,0,0,0,0,3,9,6,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step40090 : Forces 13 101 9 [1,4,7,0,0,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83476⟩, step83477⟩, step83478⟩, step83479⟩, step83480⟩, True.intro⟩, step83481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18045 : Forces 13 101 8 [1,4,7,0,0,0,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40090
  decide +kernel

end Pure13L101
