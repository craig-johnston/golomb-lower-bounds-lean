import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30173 : Forces 13 101 9 [1,0,0,0,5,0,7,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step188047 : Forces 13 101 12 [1,8,0,0,5,0,7,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step275883 : Forces 13 101 13 [1,8,11,0,5,0,7,3,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step361432 : Forces 13 101 14 [1,8,11,12,5,0,7,3,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361433 : Forces 13 101 14 [1,8,11,12,5,13,7,3,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step361434 : Forces 13 101 14 [1,8,11,12,5,0,7,3,13,0,2,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step361435 : Forces 13 101 14 [1,8,11,12,5,0,7,3,0,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step275884 : Forces 13 101 13 [1,8,11,12,5,0,7,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step361432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361433⟩, True.intro⟩, True.intro⟩, step361434⟩, step361435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275885 : Forces 13 101 13 [1,8,11,0,5,12,7,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step275886 : Forces 13 101 13 [1,8,11,0,5,0,7,3,12,0,2,4] [] Required := by
  refine priced 10002 [(222,p 0xc98a48c520628e4c931488c41852082902),(445,p 0xc98a48c5205a8e4c931488c41852082902),(222,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step361436 : Forces 13 101 14 [1,8,11,0,5,0,7,3,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step361437 : Forces 13 101 14 [1,8,11,13,5,0,7,3,0,12,2,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361438 : Forces 13 101 14 [1,8,11,0,5,13,7,3,0,12,2,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step361439 : Forces 13 101 14 [1,8,11,0,5,0,7,3,13,12,2,4] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step275887 : Forces 13 101 13 [1,8,11,0,5,0,7,3,0,12,2,4] [] Required := by
  refine splitGap ?_ step361436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361437⟩, True.intro⟩, step361438⟩, True.intro⟩, True.intro⟩, step361439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188048 : Forces 13 101 12 [1,8,11,0,5,0,7,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step275883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275884⟩, True.intro⟩, step275885⟩, True.intro⟩, True.intro⟩, step275886⟩, step275887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188049 : Forces 13 101 12 [1,8,0,11,5,0,7,3,0,0,2,4] [] Required := by
  refine priced 4999 [(403,p 0x1964c4a05a4e4c8314418834518828c2),(81,p 0x653252822398a24318818c2),(161,p 0x16a50631818c6)] ?_
  decide +kernel

theorem step188050 : Forces 13 101 12 [1,8,0,0,5,11,7,3,0,0,2,4] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a05a4e252612929134518828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step188051 : Forces 13 101 12 [1,8,0,0,5,0,7,3,11,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step188052 : Forces 13 101 12 [1,8,0,0,5,0,7,3,0,11,2,4] [] Required := by
  refine priced 9997 [(714,p 0xc98940c49c992629134518828c2),(1429,p 0x18c61218c6)] ?_
  decide +kernel

theorem step117971 : Forces 13 101 11 [1,8,0,0,5,0,7,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188048⟩, step188049⟩, True.intro⟩, step188050⟩, True.intro⟩, True.intro⟩, step188051⟩, step188052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63935 : Forces 13 101 10 [1,8,0,0,5,0,7,3,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step117971
  decide +kernel

theorem step30174 : Forces 13 101 9 [1,8,0,0,5,0,7,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63935
  decide +kernel

theorem step63936 : Forces 13 101 10 [1,0,8,0,5,0,7,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63937 : Forces 13 101 10 [1,9,8,0,5,0,7,3,0,0,2,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step63938 : Forces 13 101 10 [1,0,8,9,5,0,7,3,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63939 : Forces 13 101 10 [1,0,8,0,5,9,7,3,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63940 : Forces 13 101 10 [1,0,8,0,5,0,7,3,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63941 : Forces 13 101 10 [1,0,8,0,5,0,7,3,0,9,2,4] [] Required := by
  refine priced 9998 [(417,p 0xc98940c49c99062911883162882),(416,p 0xc98940b49c890628f1883162882),(417,p 0x318c10840a1082),(1250,p 0x18c60a1082)] ?_
  decide +kernel

theorem step30175 : Forces 13 101 9 [1,0,8,0,5,0,7,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63937⟩, True.intro⟩, step63938⟩, True.intro⟩, step63939⟩, True.intro⟩, True.intro⟩, step63940⟩, step63941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30176 : Forces 13 101 9 [1,0,0,8,5,0,7,3,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step30177 : Forces 13 101 9 [1,0,0,0,5,8,7,3,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30178 : Forces 13 101 9 [1,0,0,0,5,0,7,3,8,0,2,4] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30179 : Forces 13 101 9 [1,0,0,0,5,0,7,3,0,8,2,4] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step13890 : Forces 13 101 8 [1,0,0,0,5,0,7,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30174⟩, step30175⟩, step30176⟩, True.intro⟩, step30177⟩, True.intro⟩, True.intro⟩, step30178⟩, step30179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13891 : Forces 13 101 8 [1,0,0,0,5,0,0,3,7,0,2,4] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d320c51e5962882),(1,p 0x64c52462904d320c51a5962882),(2,p 0x631838a1082)] ?_
  decide +kernel

theorem step13892 : Forces 13 101 8 [1,0,0,0,5,0,0,3,0,7,2,4] [] Required := by
  refine priced 20 [(1,p 0x3262504d120c51a6962882),(1,p 0x3262504d120c51a5922082),(2,p 0x4a5244d18c51238a1082),(1,p 0x1118c61238a1082)] ?_
  decide +kernel

theorem step13893 : Forces 13 101 8 [1,0,0,0,0,5,0,3,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step63942 : Forces 13 101 10 [1,7,0,0,0,5,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117972 : Forces 13 101 11 [1,7,9,0,0,5,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step188053 : Forces 13 101 12 [1,7,9,10,0,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step188054 : Forces 13 101 12 [1,7,9,10,11,5,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step188055 : Forces 13 101 12 [1,7,9,10,0,5,11,3,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step275888 : Forces 13 101 13 [1,7,9,10,0,5,0,3,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275889 : Forces 13 101 13 [1,7,9,10,12,5,0,3,11,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step275890 : Forces 13 101 13 [1,7,9,10,0,5,12,3,11,0,2,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step275891 : Forces 13 101 13 [1,7,9,10,0,5,0,3,11,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step188056 : Forces 13 101 12 [1,7,9,10,0,5,0,3,11,0,2,4] [] Required := by
  refine splitGap ?_ step275888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275889⟩, True.intro⟩, step275890⟩, True.intro⟩, True.intro⟩, step275891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188057 : Forces 13 101 12 [1,7,9,10,0,5,0,3,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117973 : Forces 13 101 11 [1,7,9,10,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188054⟩, True.intro⟩, step188055⟩, True.intro⟩, step188056⟩, step188057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188058 : Forces 13 101 12 [1,7,9,0,10,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188059 : Forces 13 101 12 [1,7,9,11,10,5,0,3,0,0,2,4] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step188060 : Forces 13 101 12 [1,7,9,0,10,5,11,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step275892 : Forces 13 101 13 [1,7,9,0,10,5,0,3,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275893 : Forces 13 101 13 [1,7,9,12,10,5,0,3,11,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275894 : Forces 13 101 13 [1,7,9,0,10,5,12,3,11,0,2,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step275895 : Forces 13 101 13 [1,7,9,0,10,5,0,3,11,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step188061 : Forces 13 101 12 [1,7,9,0,10,5,0,3,11,0,2,4] [] Required := by
  refine splitGap ?_ step275892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275893⟩, True.intro⟩, True.intro⟩, step275894⟩, True.intro⟩, True.intro⟩, step275895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188062 : Forces 13 101 12 [1,7,9,0,10,5,0,3,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117974 : Forces 13 101 11 [1,7,9,0,10,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188059⟩, True.intro⟩, True.intro⟩, step188060⟩, True.intro⟩, step188061⟩, step188062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117975 : Forces 13 101 11 [1,7,9,0,0,5,10,3,0,0,2,4] [] Required := by
  refine priced 5 [(1,p 0x32992940d2c420c2104),(1,p 0x5d325281a2108)] ?_
  decide +kernel

theorem step188063 : Forces 13 101 12 [1,7,9,0,0,5,0,3,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step275896 : Forces 13 101 13 [1,7,9,11,0,5,0,3,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275897 : Forces 13 101 13 [1,7,9,11,12,5,0,3,10,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step275898 : Forces 13 101 13 [1,7,9,11,0,5,12,3,10,0,2,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step275899 : Forces 13 101 13 [1,7,9,11,0,5,0,3,10,12,2,4] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step188064 : Forces 13 101 12 [1,7,9,11,0,5,0,3,10,0,2,4] [] Required := by
  refine splitGap ?_ step275896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275897⟩, True.intro⟩, step275898⟩, True.intro⟩, True.intro⟩, step275899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188065 : Forces 13 101 12 [1,7,9,0,11,5,0,3,10,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step188066 : Forces 13 101 12 [1,7,9,0,0,5,11,3,10,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188067 : Forces 13 101 12 [1,7,9,0,0,5,0,3,10,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117976 : Forces 13 101 11 [1,7,9,0,0,5,0,3,10,0,2,4] [] Required := by
  refine splitGap ?_ step188063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188064⟩, step188065⟩, True.intro⟩, step188066⟩, True.intro⟩, True.intro⟩, step188067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117977 : Forces 13 101 11 [1,7,9,0,0,5,0,3,0,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63943 : Forces 13 101 10 [1,7,9,0,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117973⟩, step117974⟩, True.intro⟩, step117975⟩, True.intro⟩, step117976⟩, step117977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117978 : Forces 13 101 11 [1,7,0,9,0,5,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step188068 : Forces 13 101 12 [1,7,10,9,0,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step188069 : Forces 13 101 12 [1,7,10,9,11,5,0,3,0,0,2,4] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step188070 : Forces 13 101 12 [1,7,10,9,0,5,11,3,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step275900 : Forces 13 101 13 [1,7,10,9,0,5,0,3,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275901 : Forces 13 101 13 [1,7,10,9,12,5,0,3,11,0,2,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step275902 : Forces 13 101 13 [1,7,10,9,0,5,12,3,11,0,2,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step275903 : Forces 13 101 13 [1,7,10,9,0,5,0,3,11,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188071 : Forces 13 101 12 [1,7,10,9,0,5,0,3,11,0,2,4] [] Required := by
  refine splitGap ?_ step275900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275901⟩, True.intro⟩, step275902⟩, True.intro⟩, True.intro⟩, step275903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188072 : Forces 13 101 12 [1,7,10,9,0,5,0,3,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117979 : Forces 13 101 11 [1,7,10,9,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188069⟩, True.intro⟩, step188070⟩, True.intro⟩, step188071⟩, step188072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188073 : Forces 13 101 12 [1,7,0,9,10,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step188074 : Forces 13 101 12 [1,7,11,9,10,5,0,3,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step188075 : Forces 13 101 12 [1,7,0,9,10,5,11,3,0,0,2,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step188076 : Forces 13 101 12 [1,7,0,9,10,5,0,3,11,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step275904 : Forces 13 101 13 [1,7,0,9,10,5,0,3,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step275905 : Forces 13 101 13 [1,7,12,9,10,5,0,3,0,11,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step275906 : Forces 13 101 13 [1,7,0,9,10,5,12,3,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step275907 : Forces 13 101 13 [1,7,0,9,10,5,0,3,12,11,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step188077 : Forces 13 101 12 [1,7,0,9,10,5,0,3,0,11,2,4] [] Required := by
  refine splitGap ?_ step275904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275906⟩, True.intro⟩, step275907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117980 : Forces 13 101 11 [1,7,0,9,10,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188075⟩, True.intro⟩, step188076⟩, step188077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188078 : Forces 13 101 12 [1,7,0,9,0,5,10,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step188079 : Forces 13 101 12 [1,7,11,9,0,5,10,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step188080 : Forces 13 101 12 [1,7,0,9,11,5,10,3,0,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x659312818938b4984a4a34618830c2),(2,p 0xca64a5024318818c2)] ?_
  decide +kernel

theorem step188081 : Forces 13 101 12 [1,7,0,9,0,5,10,3,11,0,2,4] [] Required := by
  refine priced 5000 [(128,p 0xc98a48c520628e314626494844618830c2),(385,p 0x3262922d482231482c418820c2)] ?_
  decide +kernel

theorem step188082 : Forces 13 101 12 [1,7,0,9,0,5,10,3,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117981 : Forces 13 101 11 [1,7,0,9,0,5,10,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188079⟩, True.intro⟩, step188080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188081⟩, step188082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188083 : Forces 13 101 12 [1,7,0,9,0,5,0,3,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275908 : Forces 13 101 13 [1,7,11,9,0,5,0,3,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275909 : Forces 13 101 13 [1,7,11,9,12,5,0,3,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275910 : Forces 13 101 13 [1,7,11,9,0,5,12,3,10,0,2,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step275911 : Forces 13 101 13 [1,7,11,9,0,5,0,3,10,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step188084 : Forces 13 101 12 [1,7,11,9,0,5,0,3,10,0,2,4] [] Required := by
  refine splitGap ?_ step275908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275909⟩, True.intro⟩, step275910⟩, True.intro⟩, True.intro⟩, step275911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188085 : Forces 13 101 12 [1,7,0,9,11,5,0,3,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step188086 : Forces 13 101 12 [1,7,0,9,0,5,11,3,10,0,2,4] [] Required := by
  refine priced 5000 [(128,p 0xc98a48c520628e314626494844618830c2),(385,p 0x3262922d482231482c418820c2)] ?_
  decide +kernel

theorem step188087 : Forces 13 101 12 [1,7,0,9,0,5,0,3,10,11,2,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step117982 : Forces 13 101 11 [1,7,0,9,0,5,0,3,10,0,2,4] [] Required := by
  refine splitGap ?_ step188083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188084⟩, True.intro⟩, step188085⟩, True.intro⟩, step188086⟩, True.intro⟩, True.intro⟩, step188087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188088 : Forces 13 101 12 [1,7,0,9,0,5,0,3,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361440 : Forces 13 101 14 [1,7,11,9,0,5,0,3,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step361441 : Forces 13 101 14 [1,7,11,9,13,5,0,3,0,10,2,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step361442 : Forces 13 101 14 [1,7,11,9,0,5,13,3,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step361443 : Forces 13 101 14 [1,7,11,9,0,5,0,3,13,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step275912 : Forces 13 101 13 [1,7,11,9,0,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step361440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361441⟩, True.intro⟩, step361442⟩, True.intro⟩, step361443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188089 : Forces 13 101 12 [1,7,11,9,0,5,0,3,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275912
  decide +kernel

theorem step188090 : Forces 13 101 12 [1,7,0,9,11,5,0,3,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step188091 : Forces 13 101 12 [1,7,0,9,0,5,11,3,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step188092 : Forces 13 101 12 [1,7,0,9,0,5,0,3,11,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117983 : Forces 13 101 11 [1,7,0,9,0,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step188088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188089⟩, True.intro⟩, step188090⟩, True.intro⟩, step188091⟩, True.intro⟩, step188092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63944 : Forces 13 101 10 [1,7,0,9,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117979⟩, True.intro⟩, step117980⟩, True.intro⟩, step117981⟩, True.intro⟩, step117982⟩, step117983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117984 : Forces 13 101 11 [1,7,0,0,9,5,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step188093 : Forces 13 101 12 [1,7,10,0,9,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188094 : Forces 13 101 12 [1,7,10,11,9,5,0,3,0,0,2,4] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step188095 : Forces 13 101 12 [1,7,10,0,9,5,11,3,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step188096 : Forces 13 101 12 [1,7,10,0,9,5,0,3,11,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step188097 : Forces 13 101 12 [1,7,10,0,9,5,0,3,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117985 : Forces 13 101 11 [1,7,10,0,9,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188094⟩, True.intro⟩, True.intro⟩, step188095⟩, True.intro⟩, step188096⟩, step188097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188098 : Forces 13 101 12 [1,7,0,10,9,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step188099 : Forces 13 101 12 [1,7,11,10,9,5,0,3,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step188100 : Forces 13 101 12 [1,7,0,10,9,5,11,3,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step188101 : Forces 13 101 12 [1,7,0,10,9,5,0,3,11,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step275913 : Forces 13 101 13 [1,7,0,10,9,5,0,3,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step275914 : Forces 13 101 13 [1,7,12,10,9,5,0,3,0,11,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step275915 : Forces 13 101 13 [1,7,0,10,9,5,12,3,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step275916 : Forces 13 101 13 [1,7,0,10,9,5,0,3,12,11,2,4] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step188102 : Forces 13 101 12 [1,7,0,10,9,5,0,3,0,11,2,4] [] Required := by
  refine splitGap ?_ step275913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275915⟩, True.intro⟩, step275916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117986 : Forces 13 101 11 [1,7,0,10,9,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188100⟩, True.intro⟩, step188101⟩, step188102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117987 : Forces 13 101 11 [1,7,0,0,9,5,10,3,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117988 : Forces 13 101 11 [1,7,0,0,9,5,0,3,10,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f34518828c2),(555,p 0x19314918a41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step188103 : Forces 13 101 12 [1,7,0,0,9,5,0,3,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step361444 : Forces 13 101 14 [1,7,11,0,9,5,0,3,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step434837 : Forces 13 101 16 [1,7,11,13,9,5,0,3,0,10,2,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434838 : Forces 13 101 16 [1,7,11,13,9,5,15,3,0,10,2,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step434839 : Forces 13 101 16 [1,7,11,13,9,5,0,3,15,10,2,4] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step410148 : Forces 13 101 15 [1,7,11,13,9,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step434837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434838⟩, True.intro⟩, step434839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361445 : Forces 13 101 14 [1,7,11,13,9,5,0,3,0,10,2,4] [] Required := by
  refine advance 4 6 ?_ step410148
  decide +kernel

theorem step361446 : Forces 13 101 14 [1,7,11,0,9,5,13,3,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step361447 : Forces 13 101 14 [1,7,11,0,9,5,0,3,13,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step275917 : Forces 13 101 13 [1,7,11,0,9,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step361444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361445⟩, True.intro⟩, True.intro⟩, step361446⟩, True.intro⟩, step361447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188104 : Forces 13 101 12 [1,7,11,0,9,5,0,3,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275917
  decide +kernel

theorem step361448 : Forces 13 101 14 [1,7,0,11,9,5,0,3,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361449 : Forces 13 101 14 [1,7,13,11,9,5,0,3,0,10,2,4] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step361450 : Forces 13 101 14 [1,7,0,11,9,5,13,3,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step361451 : Forces 13 101 14 [1,7,0,11,9,5,0,3,13,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step275918 : Forces 13 101 13 [1,7,0,11,9,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step361448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361450⟩, True.intro⟩, step361451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188105 : Forces 13 101 12 [1,7,0,11,9,5,0,3,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275918
  decide +kernel

theorem step188106 : Forces 13 101 12 [1,7,0,0,9,5,11,3,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step188107 : Forces 13 101 12 [1,7,0,0,9,5,0,3,11,10,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step117989 : Forces 13 101 11 [1,7,0,0,9,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step188103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188104⟩, step188105⟩, True.intro⟩, True.intro⟩, step188106⟩, True.intro⟩, step188107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63945 : Forces 13 101 10 [1,7,0,0,9,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117985⟩, step117986⟩, True.intro⟩, True.intro⟩, step117987⟩, True.intro⟩, step117988⟩, step117989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117990 : Forces 13 101 11 [1,7,0,0,0,5,9,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step117991 : Forces 13 101 11 [1,7,10,0,0,5,9,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step188108 : Forces 13 101 12 [1,7,0,10,0,5,9,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step188109 : Forces 13 101 12 [1,7,11,10,0,5,9,3,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x174c94a0314a)] ?_
  decide +kernel

theorem step188110 : Forces 13 101 12 [1,7,0,10,11,5,9,3,0,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x659312818938b4984a4a34618830c2),(2,p 0xca64a5024318818c2)] ?_
  decide +kernel

theorem step188111 : Forces 13 101 12 [1,7,0,10,0,5,9,3,11,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step188112 : Forces 13 101 12 [1,7,0,10,0,5,9,3,0,11,2,4] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step117992 : Forces 13 101 11 [1,7,0,10,0,5,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188109⟩, True.intro⟩, step188110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188111⟩, step188112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117993 : Forces 13 101 11 [1,7,0,0,10,5,9,3,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117994 : Forces 13 101 11 [1,7,0,0,0,5,9,3,10,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step117995 : Forces 13 101 11 [1,7,0,0,0,5,9,3,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63946 : Forces 13 101 10 [1,7,0,0,0,5,9,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117991⟩, step117992⟩, step117993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117994⟩, step117995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117996 : Forces 13 101 11 [1,7,0,0,0,5,0,3,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step188113 : Forces 13 101 12 [1,7,10,0,0,5,0,3,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step361452 : Forces 13 101 14 [1,7,10,11,0,5,0,3,9,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step361453 : Forces 13 101 14 [1,7,10,11,13,5,0,3,9,0,2,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step361454 : Forces 13 101 14 [1,7,10,11,0,5,13,3,9,0,2,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step361455 : Forces 13 101 14 [1,7,10,11,0,5,0,3,9,13,2,4] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step275919 : Forces 13 101 13 [1,7,10,11,0,5,0,3,9,0,2,4] [] Required := by
  refine splitGap ?_ step361452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361453⟩, True.intro⟩, step361454⟩, True.intro⟩, True.intro⟩, step361455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188114 : Forces 13 101 12 [1,7,10,11,0,5,0,3,9,0,2,4] [] Required := by
  refine advance 7 9 ?_ step275919
  decide +kernel

theorem step188115 : Forces 13 101 12 [1,7,10,0,11,5,0,3,9,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188116 : Forces 13 101 12 [1,7,10,0,0,5,11,3,9,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x2d4a1a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step188117 : Forces 13 101 12 [1,7,10,0,0,5,0,3,9,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117997 : Forces 13 101 11 [1,7,10,0,0,5,0,3,9,0,2,4] [] Required := by
  refine splitGap ?_ step188113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188114⟩, step188115⟩, True.intro⟩, step188116⟩, True.intro⟩, True.intro⟩, step188117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188118 : Forces 13 101 12 [1,7,0,10,0,5,0,3,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361456 : Forces 13 101 14 [1,7,11,10,0,5,0,3,9,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step361457 : Forces 13 101 14 [1,7,11,10,13,5,0,3,9,0,2,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step361458 : Forces 13 101 14 [1,7,11,10,0,5,13,3,9,0,2,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step361459 : Forces 13 101 14 [1,7,11,10,0,5,0,3,9,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step275920 : Forces 13 101 13 [1,7,11,10,0,5,0,3,9,0,2,4] [] Required := by
  refine splitGap ?_ step361456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361457⟩, True.intro⟩, step361458⟩, True.intro⟩, True.intro⟩, step361459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188119 : Forces 13 101 12 [1,7,11,10,0,5,0,3,9,0,2,4] [] Required := by
  refine advance 7 9 ?_ step275920
  decide +kernel

theorem step188120 : Forces 13 101 12 [1,7,0,10,11,5,0,3,9,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939439c834518828c2),(278,p 0xc98a48c520992730939439c834418820c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step188121 : Forces 13 101 12 [1,7,0,10,0,5,11,3,9,0,2,4] [] Required := by
  refine priced 5000 [(128,p 0xc98a48c520628e314626494844618830c2),(385,p 0x3262922d482231482c418820c2)] ?_
  decide +kernel

theorem step188122 : Forces 13 101 12 [1,7,0,10,0,5,0,3,9,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117998 : Forces 13 101 11 [1,7,0,10,0,5,0,3,9,0,2,4] [] Required := by
  refine splitGap ?_ step188118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188119⟩, True.intro⟩, step188120⟩, True.intro⟩, step188121⟩, True.intro⟩, True.intro⟩, step188122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117999 : Forces 13 101 11 [1,7,0,0,10,5,0,3,9,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f34518828c2),(555,p 0x19314918a41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step118000 : Forces 13 101 11 [1,7,0,0,0,5,10,3,9,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step118001 : Forces 13 101 11 [1,7,0,0,0,5,0,3,9,10,2,4] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step63947 : Forces 13 101 10 [1,7,0,0,0,5,0,3,9,0,2,4] [] Required := by
  refine splitGap ?_ step117996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117997⟩, step117998⟩, step117999⟩, True.intro⟩, step118000⟩, True.intro⟩, True.intro⟩, step118001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118002 : Forces 13 101 11 [1,7,0,0,0,5,0,3,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step275921 : Forces 13 101 13 [1,7,10,0,0,5,0,3,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step361460 : Forces 13 101 14 [1,7,10,12,0,5,0,3,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step361461 : Forces 13 101 14 [1,7,10,12,13,5,0,3,0,9,2,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step361462 : Forces 13 101 14 [1,7,10,12,0,5,13,3,0,9,2,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step361463 : Forces 13 101 14 [1,7,10,12,0,5,0,3,13,9,2,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step275922 : Forces 13 101 13 [1,7,10,12,0,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step361460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361461⟩, True.intro⟩, step361462⟩, True.intro⟩, step361463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275923 : Forces 13 101 13 [1,7,10,0,12,5,0,3,0,9,2,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step275924 : Forces 13 101 13 [1,7,10,0,0,5,12,3,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step275925 : Forces 13 101 13 [1,7,10,0,0,5,0,3,12,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step188123 : Forces 13 101 12 [1,7,10,0,0,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step275921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275922⟩, step275923⟩, True.intro⟩, step275924⟩, True.intro⟩, step275925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118003 : Forces 13 101 11 [1,7,10,0,0,5,0,3,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step188123
  decide +kernel

theorem step275926 : Forces 13 101 13 [1,7,0,10,0,5,0,3,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361464 : Forces 13 101 14 [1,7,12,10,0,5,0,3,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step410149 : Forces 13 101 15 [1,7,12,10,13,5,0,3,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step410150 : Forces 13 101 15 [1,7,12,10,13,5,14,3,0,9,2,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step410151 : Forces 13 101 15 [1,7,12,10,13,5,0,3,14,9,2,4] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step361465 : Forces 13 101 14 [1,7,12,10,13,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step410149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410150⟩, True.intro⟩, step410151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361466 : Forces 13 101 14 [1,7,12,10,0,5,13,3,0,9,2,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step361467 : Forces 13 101 14 [1,7,12,10,0,5,0,3,13,9,2,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step275927 : Forces 13 101 13 [1,7,12,10,0,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step361464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361465⟩, True.intro⟩, step361466⟩, True.intro⟩, step361467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361468 : Forces 13 101 14 [1,7,0,10,12,5,0,3,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410152 : Forces 13 101 15 [1,7,13,10,12,5,0,3,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step410153 : Forces 13 101 15 [1,7,13,10,12,5,14,3,0,9,2,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step410154 : Forces 13 101 15 [1,7,13,10,12,5,0,3,14,9,2,4] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step361469 : Forces 13 101 14 [1,7,13,10,12,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step410152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410153⟩, True.intro⟩, step410154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410155 : Forces 13 101 15 [1,7,0,10,12,5,13,3,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410156 : Forces 13 101 15 [1,7,14,10,12,5,13,3,0,9,2,4] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step410157 : Forces 13 101 15 [1,7,0,10,12,5,13,3,14,9,2,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step361470 : Forces 13 101 14 [1,7,0,10,12,5,13,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step410155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361471 : Forces 13 101 14 [1,7,0,10,12,5,0,3,13,9,2,4] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step275928 : Forces 13 101 13 [1,7,0,10,12,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step361468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361470⟩, True.intro⟩, step361471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275929 : Forces 13 101 13 [1,7,0,10,0,5,12,3,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step275930 : Forces 13 101 13 [1,7,0,10,0,5,0,3,12,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step188124 : Forces 13 101 12 [1,7,0,10,0,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step275926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275927⟩, True.intro⟩, step275928⟩, True.intro⟩, step275929⟩, True.intro⟩, step275930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118004 : Forces 13 101 11 [1,7,0,10,0,5,0,3,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step188124
  decide +kernel

theorem step118005 : Forces 13 101 11 [1,7,0,0,10,5,0,3,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step118006 : Forces 13 101 11 [1,7,0,0,0,5,10,3,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step118007 : Forces 13 101 11 [1,7,0,0,0,5,0,3,10,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step63948 : Forces 13 101 10 [1,7,0,0,0,5,0,3,0,9,2,4] [] Required := by
  refine splitGap ?_ step118002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118003⟩, step118004⟩, step118005⟩, True.intro⟩, step118006⟩, True.intro⟩, step118007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30180 : Forces 13 101 9 [1,7,0,0,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63943⟩, step63944⟩, step63945⟩, True.intro⟩, step63946⟩, True.intro⟩, step63947⟩, step63948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13894 : Forces 13 101 8 [1,7,0,0,0,5,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30180
  decide +kernel

end Pure13L101
