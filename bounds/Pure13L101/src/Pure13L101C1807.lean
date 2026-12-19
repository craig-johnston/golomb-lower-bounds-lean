import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45046 : Forces 13 101 9 [2,1,0,0,0,7,0,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45047 : Forces 13 101 9 [2,1,8,0,0,7,0,5,0,0,6,4] [] Required := by
  refine priced 10001 [(145,p 0x32c98941324e62268c41862083102),(1449,p 0x32a92941120e61a58841842082102),(1015,p 0x2a99294111ce61a2108),(1884,p 0x5494a4294a)] ?_
  decide +kernel

theorem step92891 : Forces 13 101 10 [2,1,0,8,0,7,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92892 : Forces 13 101 10 [2,1,9,8,0,7,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92893 : Forces 13 101 10 [2,1,0,8,9,7,0,5,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step237775 : Forces 13 101 12 [2,1,0,8,0,7,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237776 : Forces 13 101 12 [2,1,11,8,0,7,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step333174 : Forces 13 101 13 [2,1,0,8,11,7,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333175 : Forces 13 101 13 [2,1,12,8,11,7,9,5,0,0,6,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step333176 : Forces 13 101 13 [2,1,0,8,11,7,9,5,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step333177 : Forces 13 101 13 [2,1,0,8,11,7,9,5,0,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step237777 : Forces 13 101 12 [2,1,0,8,11,7,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step333174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333176⟩, step333177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237778 : Forces 13 101 12 [2,1,0,8,0,7,9,5,11,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step237779 : Forces 13 101 12 [2,1,0,8,0,7,9,5,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155947 : Forces 13 101 11 [2,1,0,8,0,7,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237776⟩, True.intro⟩, step237777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237778⟩, step237779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92894 : Forces 13 101 10 [2,1,0,8,0,7,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155947
  decide +kernel

theorem step237780 : Forces 13 101 12 [2,1,0,8,0,7,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237781 : Forces 13 101 12 [2,1,11,8,0,7,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237782 : Forces 13 101 12 [2,1,0,8,11,7,0,5,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step333178 : Forces 13 101 13 [2,1,0,8,0,7,11,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333179 : Forces 13 101 13 [2,1,12,8,0,7,11,5,9,0,6,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step333180 : Forces 13 101 13 [2,1,0,8,12,7,11,5,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333181 : Forces 13 101 13 [2,1,0,8,0,7,11,5,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step237783 : Forces 13 101 12 [2,1,0,8,0,7,11,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step333178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333179⟩, True.intro⟩, step333180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237784 : Forces 13 101 12 [2,1,0,8,0,7,0,5,9,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155948 : Forces 13 101 11 [2,1,0,8,0,7,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step237780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237781⟩, True.intro⟩, step237782⟩, True.intro⟩, step237783⟩, True.intro⟩, True.intro⟩, step237784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92895 : Forces 13 101 10 [2,1,0,8,0,7,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155948
  decide +kernel

theorem step237785 : Forces 13 101 12 [2,1,0,8,0,7,0,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237786 : Forces 13 101 12 [2,1,11,8,0,7,0,5,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237787 : Forces 13 101 12 [2,1,0,8,11,7,0,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step333182 : Forces 13 101 13 [2,1,0,8,0,7,11,5,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333183 : Forces 13 101 13 [2,1,12,8,0,7,11,5,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333184 : Forces 13 101 13 [2,1,0,8,12,7,11,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step333185 : Forces 13 101 13 [2,1,0,8,0,7,11,5,12,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237788 : Forces 13 101 12 [2,1,0,8,0,7,11,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step333182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333183⟩, True.intro⟩, step333184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237789 : Forces 13 101 12 [2,1,0,8,0,7,0,5,11,9,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155949 : Forces 13 101 11 [2,1,0,8,0,7,0,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step237785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237786⟩, True.intro⟩, step237787⟩, True.intro⟩, step237788⟩, True.intro⟩, step237789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92896 : Forces 13 101 10 [2,1,0,8,0,7,0,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155949
  decide +kernel

theorem step45048 : Forces 13 101 9 [2,1,0,8,0,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92892⟩, True.intro⟩, step92893⟩, True.intro⟩, step92894⟩, True.intro⟩, step92895⟩, step92896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92897 : Forces 13 101 10 [2,1,0,0,8,7,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92898 : Forces 13 101 10 [2,1,9,0,8,7,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92899 : Forces 13 101 10 [2,1,0,9,8,7,0,5,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92900 : Forces 13 101 10 [2,1,0,0,8,7,9,5,0,0,6,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237790 : Forces 13 101 12 [2,1,0,0,8,7,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237791 : Forces 13 101 12 [2,1,11,0,8,7,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237792 : Forces 13 101 12 [2,1,0,11,8,7,0,5,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237793 : Forces 13 101 12 [2,1,0,0,8,7,11,5,9,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0x64c52462902d4714a31134618830c2),(476,p 0x19314916a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step237794 : Forces 13 101 12 [2,1,0,0,8,7,0,5,9,11,6,4] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step155950 : Forces 13 101 11 [2,1,0,0,8,7,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step237790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237791⟩, step237792⟩, True.intro⟩, True.intro⟩, step237793⟩, True.intro⟩, True.intro⟩, step237794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92901 : Forces 13 101 10 [2,1,0,0,8,7,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155950
  decide +kernel

theorem step92902 : Forces 13 101 10 [2,1,0,0,8,7,0,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step45049 : Forces 13 101 9 [2,1,0,0,8,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92898⟩, step92899⟩, True.intro⟩, True.intro⟩, step92900⟩, True.intro⟩, step92901⟩, step92902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92903 : Forces 13 101 10 [2,1,0,0,0,7,8,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step92904 : Forces 13 101 10 [2,1,9,0,0,7,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237795 : Forces 13 101 12 [2,1,0,9,0,7,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237796 : Forces 13 101 12 [2,1,11,9,0,7,8,5,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step237797 : Forces 13 101 12 [2,1,0,9,11,7,8,5,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step237798 : Forces 13 101 12 [2,1,0,9,0,7,8,5,11,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step333186 : Forces 13 101 13 [2,1,0,9,0,7,8,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333187 : Forces 13 101 13 [2,1,12,9,0,7,8,5,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step333188 : Forces 13 101 13 [2,1,0,9,12,7,8,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step333189 : Forces 13 101 13 [2,1,0,9,0,7,8,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step237799 : Forces 13 101 12 [2,1,0,9,0,7,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step333186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333187⟩, True.intro⟩, step333188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155951 : Forces 13 101 11 [2,1,0,9,0,7,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237796⟩, True.intro⟩, step237797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237798⟩, step237799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92905 : Forces 13 101 10 [2,1,0,9,0,7,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155951
  decide +kernel

theorem step92906 : Forces 13 101 10 [2,1,0,0,9,7,8,5,0,0,6,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92907 : Forces 13 101 10 [2,1,0,0,0,7,8,5,9,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92908 : Forces 13 101 10 [2,1,0,0,0,7,8,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step45050 : Forces 13 101 9 [2,1,0,0,0,7,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92904⟩, step92905⟩, step92906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92907⟩, step92908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92909 : Forces 13 101 10 [2,1,0,0,0,7,0,5,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92910 : Forces 13 101 10 [2,1,9,0,0,7,0,5,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237800 : Forces 13 101 12 [2,1,0,9,0,7,0,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237801 : Forces 13 101 12 [2,1,11,9,0,7,0,5,8,0,6,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step237802 : Forces 13 101 12 [2,1,0,9,11,7,0,5,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step237803 : Forces 13 101 12 [2,1,0,9,0,7,11,5,8,0,6,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step237804 : Forces 13 101 12 [2,1,0,9,0,7,0,5,8,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155952 : Forces 13 101 11 [2,1,0,9,0,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step237800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237801⟩, True.intro⟩, step237802⟩, True.intro⟩, step237803⟩, True.intro⟩, True.intro⟩, step237804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92911 : Forces 13 101 10 [2,1,0,9,0,7,0,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155952
  decide +kernel

theorem step237805 : Forces 13 101 12 [2,1,0,0,9,7,0,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237806 : Forces 13 101 12 [2,1,11,0,9,7,0,5,8,0,6,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step237807 : Forces 13 101 12 [2,1,0,11,9,7,0,5,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step237808 : Forces 13 101 12 [2,1,0,0,9,7,11,5,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237809 : Forces 13 101 12 [2,1,0,0,9,7,0,5,8,11,6,4] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step155953 : Forces 13 101 11 [2,1,0,0,9,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step237805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237806⟩, step237807⟩, True.intro⟩, True.intro⟩, step237808⟩, True.intro⟩, True.intro⟩, step237809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92912 : Forces 13 101 10 [2,1,0,0,9,7,0,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155953
  decide +kernel

theorem step92913 : Forces 13 101 10 [2,1,0,0,0,7,9,5,8,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92914 : Forces 13 101 10 [2,1,0,0,0,7,0,5,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45051 : Forces 13 101 9 [2,1,0,0,0,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step92909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92910⟩, step92911⟩, step92912⟩, True.intro⟩, step92913⟩, True.intro⟩, True.intro⟩, step92914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92915 : Forces 13 101 10 [2,1,0,0,0,7,0,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92916 : Forces 13 101 10 [2,1,9,0,0,7,0,5,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237810 : Forces 13 101 12 [2,1,0,9,0,7,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237811 : Forces 13 101 12 [2,1,11,9,0,7,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237812 : Forces 13 101 12 [2,1,0,9,11,7,0,5,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step237813 : Forces 13 101 12 [2,1,0,9,0,7,11,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237814 : Forces 13 101 12 [2,1,0,9,0,7,0,5,11,8,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155954 : Forces 13 101 11 [2,1,0,9,0,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237811⟩, True.intro⟩, step237812⟩, True.intro⟩, step237813⟩, True.intro⟩, step237814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92917 : Forces 13 101 10 [2,1,0,9,0,7,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155954
  decide +kernel

theorem step237815 : Forces 13 101 12 [2,1,0,0,9,7,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237816 : Forces 13 101 12 [2,1,11,0,9,7,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step333190 : Forces 13 101 13 [2,1,0,11,9,7,0,5,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333191 : Forces 13 101 13 [2,1,12,11,9,7,0,5,0,8,6,4] [] Required := by
  refine priced 9999 [(1111,p 0x3262504c839841ca),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step395918 : Forces 13 101 14 [2,1,0,11,9,7,12,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395919 : Forces 13 101 14 [2,1,13,11,9,7,12,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395920 : Forces 13 101 14 [2,1,0,11,9,7,12,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step333192 : Forces 13 101 13 [2,1,0,11,9,7,12,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step395918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333193 : Forces 13 101 13 [2,1,0,11,9,7,0,5,12,8,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step237817 : Forces 13 101 12 [2,1,0,11,9,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step333190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333192⟩, True.intro⟩, step333193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237818 : Forces 13 101 12 [2,1,0,0,9,7,11,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237819 : Forces 13 101 12 [2,1,0,0,9,7,0,5,11,8,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step155955 : Forces 13 101 11 [2,1,0,0,9,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237816⟩, step237817⟩, True.intro⟩, True.intro⟩, step237818⟩, True.intro⟩, step237819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92918 : Forces 13 101 10 [2,1,0,0,9,7,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155955
  decide +kernel

theorem step92919 : Forces 13 101 10 [2,1,0,0,0,7,9,5,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92920 : Forces 13 101 10 [2,1,0,0,0,7,0,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step45052 : Forces 13 101 9 [2,1,0,0,0,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step92915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92916⟩, step92917⟩, step92918⟩, True.intro⟩, step92919⟩, True.intro⟩, step92920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19948 : Forces 13 101 8 [2,1,0,0,0,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step45046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45047⟩, step45048⟩, step45049⟩, True.intro⟩, step45050⟩, True.intro⟩, step45051⟩, step45052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45053 : Forces 13 101 9 [2,1,0,0,0,0,7,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step45054 : Forces 13 101 9 [2,1,8,0,0,0,7,5,0,0,6,4] [] Required := by
  refine priced 2 [(1,p 0x154c94a07962108),(1,p 0x294a162108)] ?_
  decide +kernel

theorem step92921 : Forces 13 101 10 [2,1,0,8,0,0,7,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92922 : Forces 13 101 10 [2,1,9,8,0,0,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237820 : Forces 13 101 12 [2,1,0,8,9,0,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237821 : Forces 13 101 12 [2,1,11,8,9,0,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237822 : Forces 13 101 12 [2,1,0,8,9,11,7,5,0,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step237823 : Forces 13 101 12 [2,1,0,8,9,0,7,5,11,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step237824 : Forces 13 101 12 [2,1,0,8,9,0,7,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155956 : Forces 13 101 11 [2,1,0,8,9,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237821⟩, True.intro⟩, True.intro⟩, step237822⟩, True.intro⟩, True.intro⟩, step237823⟩, step237824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92923 : Forces 13 101 10 [2,1,0,8,9,0,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155956
  decide +kernel

theorem step237825 : Forces 13 101 12 [2,1,0,8,0,9,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237826 : Forces 13 101 12 [2,1,11,8,0,9,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step395921 : Forces 13 101 14 [2,1,0,8,11,9,7,5,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step395922 : Forces 13 101 14 [2,1,13,8,11,9,7,5,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step395923 : Forces 13 101 14 [2,1,0,8,11,9,7,5,13,0,6,4] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step395924 : Forces 13 101 14 [2,1,0,8,11,9,7,5,0,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step333194 : Forces 13 101 13 [2,1,0,8,11,9,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step395921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395923⟩, step395924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237827 : Forces 13 101 12 [2,1,0,8,11,9,7,5,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step333194
  decide +kernel

theorem step237828 : Forces 13 101 12 [2,1,0,8,0,9,7,5,11,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step237829 : Forces 13 101 12 [2,1,0,8,0,9,7,5,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155957 : Forces 13 101 11 [2,1,0,8,0,9,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237826⟩, True.intro⟩, step237827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237828⟩, step237829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92924 : Forces 13 101 10 [2,1,0,8,0,9,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155957
  decide +kernel

theorem step92925 : Forces 13 101 10 [2,1,0,8,0,0,7,5,9,0,6,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step237830 : Forces 13 101 12 [2,1,0,8,0,0,7,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237831 : Forces 13 101 12 [2,1,11,8,0,0,7,5,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237832 : Forces 13 101 12 [2,1,0,8,11,0,7,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395925 : Forces 13 101 14 [2,1,0,8,0,11,7,5,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395926 : Forces 13 101 14 [2,1,13,8,0,11,7,5,0,9,6,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step429069 : Forces 13 101 15 [2,1,0,8,13,11,7,5,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429070 : Forces 13 101 15 [2,1,14,8,13,11,7,5,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429071 : Forces 13 101 15 [2,1,0,8,13,11,7,5,14,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step395927 : Forces 13 101 14 [2,1,0,8,13,11,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step429069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395928 : Forces 13 101 14 [2,1,0,8,0,11,7,5,13,9,6,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step333195 : Forces 13 101 13 [2,1,0,8,0,11,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step395925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395926⟩, True.intro⟩, step395927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237833 : Forces 13 101 12 [2,1,0,8,0,11,7,5,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step333195
  decide +kernel

theorem step237834 : Forces 13 101 12 [2,1,0,8,0,0,7,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step155958 : Forces 13 101 11 [2,1,0,8,0,0,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step237830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237831⟩, True.intro⟩, step237832⟩, step237833⟩, True.intro⟩, True.intro⟩, step237834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92926 : Forces 13 101 10 [2,1,0,8,0,0,7,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155958
  decide +kernel

theorem step45055 : Forces 13 101 9 [2,1,0,8,0,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92922⟩, True.intro⟩, step92923⟩, step92924⟩, True.intro⟩, True.intro⟩, step92925⟩, step92926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92927 : Forces 13 101 10 [2,1,0,0,8,0,7,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92928 : Forces 13 101 10 [2,1,9,0,8,0,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237835 : Forces 13 101 12 [2,1,0,9,8,0,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237836 : Forces 13 101 12 [2,1,11,9,8,0,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237837 : Forces 13 101 12 [2,1,0,9,8,11,7,5,0,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step237838 : Forces 13 101 12 [2,1,0,9,8,0,7,5,11,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step237839 : Forces 13 101 12 [2,1,0,9,8,0,7,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155959 : Forces 13 101 11 [2,1,0,9,8,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237836⟩, True.intro⟩, True.intro⟩, step237837⟩, True.intro⟩, True.intro⟩, step237838⟩, step237839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92929 : Forces 13 101 10 [2,1,0,9,8,0,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155959
  decide +kernel

theorem step92930 : Forces 13 101 10 [2,1,0,0,8,9,7,5,0,0,6,4] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92931 : Forces 13 101 10 [2,1,0,0,8,0,7,5,9,0,6,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step237840 : Forces 13 101 12 [2,1,0,0,8,0,7,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237841 : Forces 13 101 12 [2,1,11,0,8,0,7,5,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237842 : Forces 13 101 12 [2,1,0,11,8,0,7,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step237843 : Forces 13 101 12 [2,1,0,0,8,11,7,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step237844 : Forces 13 101 12 [2,1,0,0,8,0,7,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155960 : Forces 13 101 11 [2,1,0,0,8,0,7,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step237840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237841⟩, step237842⟩, True.intro⟩, step237843⟩, True.intro⟩, True.intro⟩, step237844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92932 : Forces 13 101 10 [2,1,0,0,8,0,7,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155960
  decide +kernel

theorem step45056 : Forces 13 101 9 [2,1,0,0,8,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92928⟩, step92929⟩, True.intro⟩, step92930⟩, True.intro⟩, True.intro⟩, step92931⟩, step92932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92933 : Forces 13 101 10 [2,1,0,0,0,8,7,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step92934 : Forces 13 101 10 [2,1,9,0,0,8,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237845 : Forces 13 101 12 [2,1,0,9,0,8,7,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237846 : Forces 13 101 12 [2,1,11,9,0,8,7,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237847 : Forces 13 101 12 [2,1,0,9,11,8,7,5,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step237848 : Forces 13 101 12 [2,1,0,9,0,8,7,5,11,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step395929 : Forces 13 101 14 [2,1,0,9,0,8,7,5,0,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395930 : Forces 13 101 14 [2,1,13,9,0,8,7,5,0,11,6,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step395931 : Forces 13 101 14 [2,1,0,9,13,8,7,5,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step395932 : Forces 13 101 14 [2,1,0,9,0,8,7,5,13,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333196 : Forces 13 101 13 [2,1,0,9,0,8,7,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step395929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395930⟩, True.intro⟩, step395931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237849 : Forces 13 101 12 [2,1,0,9,0,8,7,5,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step333196
  decide +kernel

theorem step155961 : Forces 13 101 11 [2,1,0,9,0,8,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237846⟩, True.intro⟩, step237847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237848⟩, step237849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92935 : Forces 13 101 10 [2,1,0,9,0,8,7,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155961
  decide +kernel

theorem step92936 : Forces 13 101 10 [2,1,0,0,9,8,7,5,0,0,6,4] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92937 : Forces 13 101 10 [2,1,0,0,0,8,7,5,9,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92938 : Forces 13 101 10 [2,1,0,0,0,8,7,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step45057 : Forces 13 101 9 [2,1,0,0,0,8,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92934⟩, step92935⟩, step92936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92937⟩, step92938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45058 : Forces 13 101 9 [2,1,0,0,0,0,7,5,8,0,6,4] [] Required := by
  refine priced 9999 [(278,p 0x326292314816a3934cf2c518828c2),(139,p 0x326292314816a39344f2c518828c2),(416,p 0x3262922d4814a39344f2c518828c2),(278,p 0xc96a4933cb24418820c2),(278,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step92939 : Forces 13 101 10 [2,1,0,0,0,0,7,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step92940 : Forces 13 101 10 [2,1,9,0,0,0,7,5,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237850 : Forces 13 101 12 [2,1,0,9,0,0,7,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237851 : Forces 13 101 12 [2,1,11,9,0,0,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395933 : Forces 13 101 14 [2,1,0,9,11,0,7,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395934 : Forces 13 101 14 [2,1,13,9,11,0,7,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395935 : Forces 13 101 14 [2,1,0,9,11,13,7,5,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step395936 : Forces 13 101 14 [2,1,0,9,11,0,7,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step333197 : Forces 13 101 13 [2,1,0,9,11,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step395933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395934⟩, True.intro⟩, True.intro⟩, step395935⟩, True.intro⟩, True.intro⟩, step395936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237852 : Forces 13 101 12 [2,1,0,9,11,0,7,5,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step333197
  decide +kernel

theorem step237853 : Forces 13 101 12 [2,1,0,9,0,11,7,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237854 : Forces 13 101 12 [2,1,0,9,0,0,7,5,11,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step155962 : Forces 13 101 11 [2,1,0,9,0,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237851⟩, True.intro⟩, step237852⟩, step237853⟩, True.intro⟩, True.intro⟩, step237854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92941 : Forces 13 101 10 [2,1,0,9,0,0,7,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155962
  decide +kernel

theorem step237855 : Forces 13 101 12 [2,1,0,0,9,0,7,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237856 : Forces 13 101 12 [2,1,11,0,9,0,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395937 : Forces 13 101 14 [2,1,0,11,9,0,7,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395938 : Forces 13 101 14 [2,1,13,11,9,0,7,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395939 : Forces 13 101 14 [2,1,0,11,9,13,7,5,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step395940 : Forces 13 101 14 [2,1,0,11,9,0,7,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step333198 : Forces 13 101 13 [2,1,0,11,9,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step395937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395938⟩, True.intro⟩, True.intro⟩, step395939⟩, True.intro⟩, True.intro⟩, step395940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237857 : Forces 13 101 12 [2,1,0,11,9,0,7,5,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step333198
  decide +kernel

theorem step237858 : Forces 13 101 12 [2,1,0,0,9,11,7,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237859 : Forces 13 101 12 [2,1,0,0,9,0,7,5,11,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155963 : Forces 13 101 11 [2,1,0,0,9,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237856⟩, step237857⟩, True.intro⟩, step237858⟩, True.intro⟩, True.intro⟩, step237859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92942 : Forces 13 101 10 [2,1,0,0,9,0,7,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155963
  decide +kernel

theorem step237860 : Forces 13 101 12 [2,1,0,0,0,9,7,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step237861 : Forces 13 101 12 [2,1,11,0,0,9,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395941 : Forces 13 101 14 [2,1,0,11,0,9,7,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395942 : Forces 13 101 14 [2,1,13,11,0,9,7,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443267 : Forces 13 101 16 [2,1,0,11,13,9,7,5,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443268 : Forces 13 101 16 [2,1,15,11,13,9,7,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443269 : Forces 13 101 16 [2,1,0,11,13,9,7,5,15,8,6,4] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step429072 : Forces 13 101 15 [2,1,0,11,13,9,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step443267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395943 : Forces 13 101 14 [2,1,0,11,13,9,7,5,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step429072
  decide +kernel

theorem step395944 : Forces 13 101 14 [2,1,0,11,0,9,7,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step333199 : Forces 13 101 13 [2,1,0,11,0,9,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step395941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395942⟩, True.intro⟩, step395943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237862 : Forces 13 101 12 [2,1,0,11,0,9,7,5,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step333199
  decide +kernel

theorem step237863 : Forces 13 101 12 [2,1,0,0,11,9,7,5,0,8,6,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step237864 : Forces 13 101 12 [2,1,0,0,0,9,7,5,11,8,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step155964 : Forces 13 101 11 [2,1,0,0,0,9,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237861⟩, step237862⟩, step237863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92943 : Forces 13 101 10 [2,1,0,0,0,9,7,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155964
  decide +kernel

theorem step92944 : Forces 13 101 10 [2,1,0,0,0,0,7,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step45059 : Forces 13 101 9 [2,1,0,0,0,0,7,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step92939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92940⟩, step92941⟩, step92942⟩, step92943⟩, True.intro⟩, True.intro⟩, step92944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19949 : Forces 13 101 8 [2,1,0,0,0,0,7,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step45053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45054⟩, step45055⟩, step45056⟩, step45057⟩, True.intro⟩, True.intro⟩, step45058⟩, step45059⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
