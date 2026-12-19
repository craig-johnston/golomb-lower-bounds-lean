import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step112367 : Forces 13 101 11 [1,5,9,0,0,8,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step179926 : Forces 13 101 12 [1,5,9,10,0,8,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step179927 : Forces 13 101 12 [1,5,9,10,11,8,0,2,0,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step179928 : Forces 13 101 12 [1,5,9,10,0,8,11,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step267814 : Forces 13 101 13 [1,5,9,10,0,8,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step267815 : Forces 13 101 13 [1,5,9,10,12,8,0,2,11,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step267816 : Forces 13 101 13 [1,5,9,10,0,8,12,2,11,0,3,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step267817 : Forces 13 101 13 [1,5,9,10,0,8,0,2,11,12,3,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179929 : Forces 13 101 12 [1,5,9,10,0,8,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267815⟩, True.intro⟩, step267816⟩, True.intro⟩, True.intro⟩, step267817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179930 : Forces 13 101 12 [1,5,9,10,0,8,0,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112368 : Forces 13 101 11 [1,5,9,10,0,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179927⟩, True.intro⟩, step179928⟩, True.intro⟩, step179929⟩, step179930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179931 : Forces 13 101 12 [1,5,9,0,10,8,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step267818 : Forces 13 101 13 [1,5,9,11,10,8,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step267819 : Forces 13 101 13 [1,5,9,11,10,8,12,2,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267820 : Forces 13 101 13 [1,5,9,11,10,8,0,2,12,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step267821 : Forces 13 101 13 [1,5,9,11,10,8,0,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step179932 : Forces 13 101 12 [1,5,9,11,10,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267819⟩, True.intro⟩, step267820⟩, step267821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179933 : Forces 13 101 12 [1,5,9,0,10,8,11,2,0,0,3,4] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162106),(1666,p 0x174c94a02908),(1667,p 0x154c94a02108)] ?_
  decide +kernel

theorem step267822 : Forces 13 101 13 [1,5,9,0,10,8,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step267823 : Forces 13 101 13 [1,5,9,12,10,8,0,2,11,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step267824 : Forces 13 101 13 [1,5,9,0,10,8,12,2,11,0,3,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267825 : Forces 13 101 13 [1,5,9,0,10,8,0,2,11,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step179934 : Forces 13 101 12 [1,5,9,0,10,8,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267823⟩, True.intro⟩, True.intro⟩, step267824⟩, True.intro⟩, True.intro⟩, step267825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179935 : Forces 13 101 12 [1,5,9,0,10,8,0,2,0,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step112369 : Forces 13 101 11 [1,5,9,0,10,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179932⟩, True.intro⟩, True.intro⟩, step179933⟩, True.intro⟩, step179934⟩, step179935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112370 : Forces 13 101 11 [1,5,9,0,0,8,10,2,0,0,3,4] [] Required := by
  refine priced 10001 [(769,p 0xca64a5025271a58841842082102),(513,p 0x32992940949c6962106),(1539,p 0x65325281a2908),(512,p 0x6532528162108),(1026,p 0x132528162108)] ?_
  decide +kernel

theorem step179936 : Forces 13 101 12 [1,5,9,0,0,8,0,2,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step357382 : Forces 13 101 14 [1,5,9,11,0,8,0,2,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step357383 : Forces 13 101 14 [1,5,9,11,13,8,0,2,10,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step357384 : Forces 13 101 14 [1,5,9,11,0,8,13,2,10,0,3,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step357385 : Forces 13 101 14 [1,5,9,11,0,8,0,2,10,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267826 : Forces 13 101 13 [1,5,9,11,0,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step357382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357383⟩, True.intro⟩, step357384⟩, True.intro⟩, True.intro⟩, step357385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179937 : Forces 13 101 12 [1,5,9,11,0,8,0,2,10,0,3,4] [] Required := by
  refine advance 7 9 ?_ step267826
  decide +kernel

theorem step357386 : Forces 13 101 14 [1,5,9,0,11,8,0,2,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step357387 : Forces 13 101 14 [1,5,9,13,11,8,0,2,10,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step357388 : Forces 13 101 14 [1,5,9,0,11,8,13,2,10,0,3,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step357389 : Forces 13 101 14 [1,5,9,0,11,8,0,2,10,13,3,4] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step267827 : Forces 13 101 13 [1,5,9,0,11,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step357386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357387⟩, True.intro⟩, True.intro⟩, step357388⟩, True.intro⟩, True.intro⟩, step357389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179938 : Forces 13 101 12 [1,5,9,0,11,8,0,2,10,0,3,4] [] Required := by
  refine advance 7 9 ?_ step267827
  decide +kernel

theorem step179939 : Forces 13 101 12 [1,5,9,0,0,8,11,2,10,0,3,4] [] Required := by
  refine priced 10002 [(741,p 0x64c524629031472278a41842082102),(370,p 0x314a162108),(3704,p 0x162108)] ?_
  decide +kernel

theorem step179940 : Forces 13 101 12 [1,5,9,0,0,8,0,2,10,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112371 : Forces 13 101 11 [1,5,9,0,0,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step179936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179937⟩, step179938⟩, True.intro⟩, step179939⟩, True.intro⟩, True.intro⟩, step179940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112372 : Forces 13 101 11 [1,5,9,0,0,8,0,2,0,10,3,4] [] Required := by
  refine priced 10001 [(667,p 0xb94941120e61a58841842082102),(333,p 0x992941120e61a58841842082102),(1000,p 0x992940839c6962106),(2000,p 0x264a5020e71a2108)] ?_
  decide +kernel

theorem step59825 : Forces 13 101 10 [1,5,9,0,0,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112368⟩, step112369⟩, True.intro⟩, step112370⟩, True.intro⟩, step112371⟩, step112372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112373 : Forces 13 101 11 [1,5,0,9,0,8,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179941 : Forces 13 101 12 [1,5,10,9,0,8,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step179942 : Forces 13 101 12 [1,5,10,9,11,8,0,2,0,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step179943 : Forces 13 101 12 [1,5,10,9,0,8,11,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step267828 : Forces 13 101 13 [1,5,10,9,0,8,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step267829 : Forces 13 101 13 [1,5,10,9,12,8,0,2,11,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step267830 : Forces 13 101 13 [1,5,10,9,0,8,12,2,11,0,3,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step267831 : Forces 13 101 13 [1,5,10,9,0,8,0,2,11,12,3,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179944 : Forces 13 101 12 [1,5,10,9,0,8,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267829⟩, True.intro⟩, step267830⟩, True.intro⟩, True.intro⟩, step267831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179945 : Forces 13 101 12 [1,5,10,9,0,8,0,2,0,11,3,4] [] Required := by
  refine priced 10 [(1,p 0xb96941120e61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step112374 : Forces 13 101 11 [1,5,10,9,0,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179942⟩, True.intro⟩, step179943⟩, True.intro⟩, step179944⟩, step179945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179946 : Forces 13 101 12 [1,5,0,9,10,8,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step267832 : Forces 13 101 13 [1,5,11,9,10,8,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step267833 : Forces 13 101 13 [1,5,11,9,10,8,12,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step267834 : Forces 13 101 13 [1,5,11,9,10,8,0,2,12,0,3,4] [] Required := by
  refine priced 9999 [(270,p 0xc98a48c520a92730939439c8),(541,p 0x64c52462904c939849ca),(270,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step267835 : Forces 13 101 13 [1,5,11,9,10,8,0,2,0,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179947 : Forces 13 101 12 [1,5,11,9,10,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267833⟩, True.intro⟩, step267834⟩, step267835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179948 : Forces 13 101 12 [1,5,0,9,10,8,11,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step267836 : Forces 13 101 13 [1,5,0,9,10,8,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step267837 : Forces 13 101 13 [1,5,12,9,10,8,0,2,11,0,3,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step267838 : Forces 13 101 13 [1,5,0,9,10,8,12,2,11,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step267839 : Forces 13 101 13 [1,5,0,9,10,8,0,2,11,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179949 : Forces 13 101 12 [1,5,0,9,10,8,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267838⟩, True.intro⟩, True.intro⟩, step267839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179950 : Forces 13 101 12 [1,5,0,9,10,8,0,2,0,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step112375 : Forces 13 101 11 [1,5,0,9,10,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179948⟩, True.intro⟩, step179949⟩, step179950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179951 : Forces 13 101 12 [1,5,0,9,0,8,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step179952 : Forces 13 101 12 [1,5,11,9,0,8,10,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step179953 : Forces 13 101 12 [1,5,0,9,11,8,10,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step408104 : Forces 13 101 15 [1,5,0,9,0,8,10,2,11,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408105 : Forces 13 101 15 [1,5,14,9,0,8,10,2,11,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step408106 : Forces 13 101 15 [1,5,0,9,14,8,10,2,11,0,3,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408107 : Forces 13 101 15 [1,5,0,9,0,8,10,2,11,14,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step357390 : Forces 13 101 14 [1,5,0,9,0,8,10,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step408104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408105⟩, True.intro⟩, step408106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267840 : Forces 13 101 13 [1,5,0,9,0,8,10,2,11,0,3,4] [] Required := by
  refine advance 7 9 ?_ step357390
  decide +kernel

theorem step179954 : Forces 13 101 12 [1,5,0,9,0,8,10,2,11,0,3,4] [] Required := by
  refine advance 6 8 ?_ step267840
  decide +kernel

theorem step179955 : Forces 13 101 12 [1,5,0,9,0,8,10,2,0,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step112376 : Forces 13 101 11 [1,5,0,9,0,8,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179952⟩, True.intro⟩, step179953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179954⟩, step179955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179956 : Forces 13 101 12 [1,5,0,9,0,8,0,2,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357391 : Forces 13 101 14 [1,5,11,9,0,8,0,2,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408108 : Forces 13 101 15 [1,5,11,9,13,8,0,2,10,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408109 : Forces 13 101 15 [1,5,11,9,13,8,14,2,10,0,3,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step408110 : Forces 13 101 15 [1,5,11,9,13,8,0,2,10,14,3,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step357392 : Forces 13 101 14 [1,5,11,9,13,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step408108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408109⟩, True.intro⟩, True.intro⟩, step408110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357393 : Forces 13 101 14 [1,5,11,9,0,8,13,2,10,0,3,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step357394 : Forces 13 101 14 [1,5,11,9,0,8,0,2,10,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267841 : Forces 13 101 13 [1,5,11,9,0,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step357391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357392⟩, True.intro⟩, step357393⟩, True.intro⟩, True.intro⟩, step357394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179957 : Forces 13 101 12 [1,5,11,9,0,8,0,2,10,0,3,4] [] Required := by
  refine advance 7 9 ?_ step267841
  decide +kernel

theorem step357395 : Forces 13 101 14 [1,5,0,9,11,8,0,2,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step357396 : Forces 13 101 14 [1,5,13,9,11,8,0,2,10,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357397 : Forces 13 101 14 [1,5,0,9,11,8,13,2,10,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357398 : Forces 13 101 14 [1,5,0,9,11,8,0,2,10,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267842 : Forces 13 101 13 [1,5,0,9,11,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step357395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357397⟩, True.intro⟩, True.intro⟩, step357398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179958 : Forces 13 101 12 [1,5,0,9,11,8,0,2,10,0,3,4] [] Required := by
  refine advance 7 9 ?_ step267842
  decide +kernel

theorem step179959 : Forces 13 101 12 [1,5,0,9,0,8,11,2,10,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step179960 : Forces 13 101 12 [1,5,0,9,0,8,0,2,10,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112377 : Forces 13 101 11 [1,5,0,9,0,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step179956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179957⟩, True.intro⟩, step179958⟩, True.intro⟩, step179959⟩, True.intro⟩, True.intro⟩, step179960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179961 : Forces 13 101 12 [1,5,0,9,0,8,0,2,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179962 : Forces 13 101 12 [1,5,11,9,0,8,0,2,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step267843 : Forces 13 101 13 [1,5,0,9,11,8,0,2,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step267844 : Forces 13 101 13 [1,5,12,9,11,8,0,2,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267845 : Forces 13 101 13 [1,5,0,9,11,8,12,2,0,10,3,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step267846 : Forces 13 101 13 [1,5,0,9,11,8,0,2,12,10,3,4] [] Required := by
  refine priced 9999 [(667,p 0x992730839439c82c518828c2),(666,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step179963 : Forces 13 101 12 [1,5,0,9,11,8,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step267843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267845⟩, True.intro⟩, step267846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179964 : Forces 13 101 12 [1,5,0,9,0,8,11,2,0,10,3,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step179965 : Forces 13 101 12 [1,5,0,9,0,8,0,2,11,10,3,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112378 : Forces 13 101 11 [1,5,0,9,0,8,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step179961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179962⟩, True.intro⟩, step179963⟩, True.intro⟩, step179964⟩, True.intro⟩, step179965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59826 : Forces 13 101 10 [1,5,0,9,0,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112374⟩, True.intro⟩, step112375⟩, True.intro⟩, step112376⟩, True.intro⟩, step112377⟩, step112378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112379 : Forces 13 101 11 [1,5,0,0,9,8,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step179966 : Forces 13 101 12 [1,5,10,0,9,8,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step267847 : Forces 13 101 13 [1,5,10,11,9,8,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step267848 : Forces 13 101 13 [1,5,10,11,9,8,12,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step267849 : Forces 13 101 13 [1,5,10,11,9,8,0,2,12,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step267850 : Forces 13 101 13 [1,5,10,11,9,8,0,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step179967 : Forces 13 101 12 [1,5,10,11,9,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267848⟩, True.intro⟩, step267849⟩, step267850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179968 : Forces 13 101 12 [1,5,10,0,9,8,11,2,0,0,3,4] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162106),(1666,p 0x174c94a02908),(1667,p 0x154c94a02108)] ?_
  decide +kernel

theorem step267851 : Forces 13 101 13 [1,5,10,0,9,8,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step267852 : Forces 13 101 13 [1,5,10,12,9,8,0,2,11,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904c939841ca),(556,p 0x41ce)] ?_
  decide +kernel

theorem step267853 : Forces 13 101 13 [1,5,10,0,9,8,12,2,11,0,3,4] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step267854 : Forces 13 101 13 [1,5,10,0,9,8,0,2,11,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step179969 : Forces 13 101 12 [1,5,10,0,9,8,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267852⟩, True.intro⟩, True.intro⟩, step267853⟩, True.intro⟩, True.intro⟩, step267854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267855 : Forces 13 101 13 [1,5,10,0,9,8,0,2,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step267856 : Forces 13 101 13 [1,5,10,12,9,8,0,2,0,11,3,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step267857 : Forces 13 101 13 [1,5,10,0,9,8,12,2,0,11,3,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step267858 : Forces 13 101 13 [1,5,10,0,9,8,0,2,12,11,3,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step179970 : Forces 13 101 12 [1,5,10,0,9,8,0,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step267855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267856⟩, True.intro⟩, True.intro⟩, step267857⟩, True.intro⟩, step267858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112380 : Forces 13 101 11 [1,5,10,0,9,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179967⟩, True.intro⟩, True.intro⟩, step179968⟩, True.intro⟩, step179969⟩, step179970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179971 : Forces 13 101 12 [1,5,0,10,9,8,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179972 : Forces 13 101 12 [1,5,11,10,9,8,0,2,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step179973 : Forces 13 101 12 [1,5,0,10,9,8,11,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step267859 : Forces 13 101 13 [1,5,0,10,9,8,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step267860 : Forces 13 101 13 [1,5,12,10,9,8,0,2,11,0,3,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step267861 : Forces 13 101 13 [1,5,0,10,9,8,12,2,11,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step267862 : Forces 13 101 13 [1,5,0,10,9,8,0,2,11,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179974 : Forces 13 101 12 [1,5,0,10,9,8,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267861⟩, True.intro⟩, True.intro⟩, step267862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267863 : Forces 13 101 13 [1,5,0,10,9,8,0,2,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step267864 : Forces 13 101 13 [1,5,12,10,9,8,0,2,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step267865 : Forces 13 101 13 [1,5,0,10,9,8,12,2,0,11,3,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step267866 : Forces 13 101 13 [1,5,0,10,9,8,0,2,12,11,3,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step179975 : Forces 13 101 12 [1,5,0,10,9,8,0,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step267863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267865⟩, True.intro⟩, step267866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112381 : Forces 13 101 11 [1,5,0,10,9,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179973⟩, True.intro⟩, step179974⟩, step179975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179976 : Forces 13 101 12 [1,5,0,0,9,8,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step179977 : Forces 13 101 12 [1,5,11,0,9,8,10,2,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step179978 : Forces 13 101 12 [1,5,0,11,9,8,10,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step179979 : Forces 13 101 12 [1,5,0,0,9,8,10,2,11,0,3,4] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step179980 : Forces 13 101 12 [1,5,0,0,9,8,10,2,0,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step112382 : Forces 13 101 11 [1,5,0,0,9,8,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179977⟩, step179978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179979⟩, step179980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179981 : Forces 13 101 12 [1,5,0,0,9,8,0,2,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step179982 : Forces 13 101 12 [1,5,11,0,9,8,0,2,10,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step179983 : Forces 13 101 12 [1,5,0,11,9,8,0,2,10,0,3,4] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step179984 : Forces 13 101 12 [1,5,0,0,9,8,11,2,10,0,3,4] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step179985 : Forces 13 101 12 [1,5,0,0,9,8,0,2,10,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step112383 : Forces 13 101 11 [1,5,0,0,9,8,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step179981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179982⟩, step179983⟩, True.intro⟩, True.intro⟩, step179984⟩, True.intro⟩, True.intro⟩, step179985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112384 : Forces 13 101 11 [1,5,0,0,9,8,0,2,0,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step59827 : Forces 13 101 10 [1,5,0,0,9,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112380⟩, step112381⟩, True.intro⟩, True.intro⟩, step112382⟩, True.intro⟩, step112383⟩, step112384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112385 : Forces 13 101 11 [1,5,0,0,0,8,9,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step112386 : Forces 13 101 11 [1,5,10,0,0,8,9,2,0,0,3,4] [] Required := by
  refine priced 10001 [(769,p 0xca64a5025271a58841842082102),(513,p 0x32992940949c6962106),(1539,p 0x65325281a2908),(512,p 0x6532528162108),(1026,p 0x132528162108)] ?_
  decide +kernel

theorem step267867 : Forces 13 101 13 [1,5,0,10,0,8,9,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step267868 : Forces 13 101 13 [1,5,12,10,0,8,9,2,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step357399 : Forces 13 101 14 [1,5,0,10,12,8,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357400 : Forces 13 101 14 [1,5,13,10,12,8,9,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step357401 : Forces 13 101 14 [1,5,0,10,12,8,9,2,13,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357402 : Forces 13 101 14 [1,5,0,10,12,8,9,2,0,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267869 : Forces 13 101 13 [1,5,0,10,12,8,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357401⟩, step357402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357403 : Forces 13 101 14 [1,5,0,10,0,8,9,2,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357404 : Forces 13 101 14 [1,5,13,10,0,8,9,2,12,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step357405 : Forces 13 101 14 [1,5,0,10,13,8,9,2,12,0,3,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step357406 : Forces 13 101 14 [1,5,0,10,0,8,9,2,12,13,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step267870 : Forces 13 101 13 [1,5,0,10,0,8,9,2,12,0,3,4] [] Required := by
  refine splitGap ?_ step357403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357404⟩, True.intro⟩, step357405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267871 : Forces 13 101 13 [1,5,0,10,0,8,9,2,0,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step179986 : Forces 13 101 12 [1,5,0,10,0,8,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267868⟩, True.intro⟩, step267869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267870⟩, step267871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112387 : Forces 13 101 11 [1,5,0,10,0,8,9,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step179986
  decide +kernel

theorem step267872 : Forces 13 101 13 [1,5,0,0,10,8,9,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step267873 : Forces 13 101 13 [1,5,12,0,10,8,9,2,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step357407 : Forces 13 101 14 [1,5,0,12,10,8,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357408 : Forces 13 101 14 [1,5,13,12,10,8,9,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step357409 : Forces 13 101 14 [1,5,0,12,10,8,9,2,13,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357410 : Forces 13 101 14 [1,5,0,12,10,8,9,2,0,13,3,4] [] Required := by
  refine priced 9999 [(370,p 0x19312818938a4984a4a2c518828c2),(2223,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step267874 : Forces 13 101 13 [1,5,0,12,10,8,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357409⟩, step357410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267875 : Forces 13 101 13 [1,5,0,0,10,8,9,2,12,0,3,4] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step267876 : Forces 13 101 13 [1,5,0,0,10,8,9,2,0,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step179987 : Forces 13 101 12 [1,5,0,0,10,8,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267873⟩, step267874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267875⟩, step267876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112388 : Forces 13 101 11 [1,5,0,0,10,8,9,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step179987
  decide +kernel

theorem step112389 : Forces 13 101 11 [1,5,0,0,0,8,9,2,10,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a40c51c5a8c4d134518828c2),(2,p 0x629434b1c318818c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step112390 : Forces 13 101 11 [1,5,0,0,0,8,9,2,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step59828 : Forces 13 101 10 [1,5,0,0,0,8,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112386⟩, step112387⟩, step112388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112389⟩, step112390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112391 : Forces 13 101 11 [1,5,0,0,0,8,0,2,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step112392 : Forces 13 101 11 [1,5,10,0,0,8,0,2,9,0,3,4] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e62268a41852082902),(727,p 0x19314918a41324e62268a41852082902),(182,p 0x19314918a41324e62268a41842082102),(545,p 0x20e7162108)] ?_
  decide +kernel

theorem step267877 : Forces 13 101 13 [1,5,0,10,0,8,0,2,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357411 : Forces 13 101 14 [1,5,12,10,0,8,0,2,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408111 : Forces 13 101 15 [1,5,12,10,13,8,0,2,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408112 : Forces 13 101 15 [1,5,12,10,13,8,14,2,9,0,3,4] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step408113 : Forces 13 101 15 [1,5,12,10,13,8,0,2,9,14,3,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step357412 : Forces 13 101 14 [1,5,12,10,13,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step408111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408112⟩, True.intro⟩, True.intro⟩, step408113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357413 : Forces 13 101 14 [1,5,12,10,0,8,13,2,9,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904462902946)] ?_
  decide +kernel

theorem step357414 : Forces 13 101 14 [1,5,12,10,0,8,0,2,9,13,3,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step267878 : Forces 13 101 13 [1,5,12,10,0,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step357411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357412⟩, True.intro⟩, step357413⟩, True.intro⟩, True.intro⟩, step357414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357415 : Forces 13 101 14 [1,5,0,10,12,8,0,2,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step408114 : Forces 13 101 15 [1,5,13,10,12,8,0,2,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408115 : Forces 13 101 15 [1,5,13,10,12,8,14,2,9,0,3,4] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step408116 : Forces 13 101 15 [1,5,13,10,12,8,0,2,9,14,3,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step357416 : Forces 13 101 14 [1,5,13,10,12,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step408114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408115⟩, True.intro⟩, True.intro⟩, step408116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357417 : Forces 13 101 14 [1,5,0,10,12,8,13,2,9,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357418 : Forces 13 101 14 [1,5,0,10,12,8,0,2,9,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267879 : Forces 13 101 13 [1,5,0,10,12,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step357415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357417⟩, True.intro⟩, True.intro⟩, step357418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267880 : Forces 13 101 13 [1,5,0,10,0,8,12,2,9,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step267881 : Forces 13 101 13 [1,5,0,10,0,8,0,2,9,12,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step179988 : Forces 13 101 12 [1,5,0,10,0,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step267877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267878⟩, True.intro⟩, step267879⟩, True.intro⟩, step267880⟩, True.intro⟩, True.intro⟩, step267881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112393 : Forces 13 101 11 [1,5,0,10,0,8,0,2,9,0,3,4] [] Required := by
  refine advance 7 9 ?_ step179988
  decide +kernel

theorem step267882 : Forces 13 101 13 [1,5,0,0,10,8,0,2,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step267883 : Forces 13 101 13 [1,5,12,0,10,8,0,2,9,0,3,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step357419 : Forces 13 101 14 [1,5,0,12,10,8,0,2,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step357420 : Forces 13 101 14 [1,5,13,12,10,8,0,2,9,0,3,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step357421 : Forces 13 101 14 [1,5,0,12,10,8,13,2,9,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357422 : Forces 13 101 14 [1,5,0,12,10,8,0,2,9,13,3,4] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step267884 : Forces 13 101 13 [1,5,0,12,10,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step357419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357421⟩, True.intro⟩, True.intro⟩, step357422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267885 : Forces 13 101 13 [1,5,0,0,10,8,12,2,9,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step267886 : Forces 13 101 13 [1,5,0,0,10,8,0,2,9,12,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step179989 : Forces 13 101 12 [1,5,0,0,10,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step267882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267883⟩, step267884⟩, True.intro⟩, True.intro⟩, step267885⟩, True.intro⟩, True.intro⟩, step267886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112394 : Forces 13 101 11 [1,5,0,0,10,8,0,2,9,0,3,4] [] Required := by
  refine advance 7 9 ?_ step179989
  decide +kernel

theorem step112395 : Forces 13 101 11 [1,5,0,0,0,8,10,2,9,0,3,4] [] Required := by
  refine priced 9998 [(526,p 0x19314918a40c51c528c4d134518828c2),(351,p 0x64c524629044d24418820c2),(1053,p 0x1648e18c4),(526,p 0x1218c6)] ?_
  decide +kernel

theorem step112396 : Forces 13 101 11 [1,5,0,0,0,8,0,2,9,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59829 : Forces 13 101 10 [1,5,0,0,0,8,0,2,9,0,3,4] [] Required := by
  refine splitGap ?_ step112391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112392⟩, step112393⟩, step112394⟩, True.intro⟩, step112395⟩, True.intro⟩, True.intro⟩, step112396⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
